/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.SparseSignal.Alignment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Notation

/-!
# Sparse Recovery Under Random Noise

This module turns the pathwise recovery guarantee into a probability bound for any noise
with a finite second moment. No independence or symmetry is needed.

## Main theorems

* `prob_noise_small_ge`: noise of second moment `σsq` is smaller than `τ` with probability
  at least `1 - σsq / τ ^ 2`.
* `prob_zsharp_gain_ge`: with that probability ZSharp gains at least `3/5` of the best
  first-order gain, and at least as much as SAM.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- **Markov Bound on the Noise**: noise with second moment at most `σsq` is smaller than
`τ` with probability at least `1 - σsq / τ ^ 2`. -/
theorem prob_noise_small_ge (ξ : Ω → W ι) {σsq τ : ℝ} (hτ : 0 < τ)
    (h_int : Integrable (fun ω => ‖ξ ω‖ ^ 2) ℙ) (h_var : 𝔼[fun ω => ‖ξ ω‖ ^ 2] ≤ σsq) :
    1 - σsq / τ ^ 2 ≤ (ℙ : Measure Ω).real {ω | ‖ξ ω‖ < τ} := by
  have h_markov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => sq_nonneg ‖ξ ω‖) h_int (τ ^ 2)
  have h_tail : (ℙ : Measure Ω).real {ω | τ ^ 2 ≤ ‖ξ ω‖ ^ 2} ≤ σsq / τ ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h_markov.trans h_var
  have h_cover : {ω | ‖ξ ω‖ < τ} ∪ {ω | τ ^ 2 ≤ ‖ξ ω‖ ^ 2} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    rcases lt_or_ge ‖ξ ω‖ τ with h | h
    · exact Or.inl h
    · exact Or.inr (pow_le_pow_left₀ hτ.le h 2)
  have h_union := measureReal_union_le (μ := (ℙ : Measure Ω))
    {ω | ‖ξ ω‖ < τ} {ω | τ ^ 2 ≤ ‖ξ ω‖ ^ 2}
  rw [h_cover, probReal_univ] at h_union
  linarith

/-- **Filtering Helps With High Probability**: let the true gradient `s` vanish outside
`S`, let every signal entry exceed `4 * τ` plus twice its layer's mean signal, and let the
percentile match the size of `S`. Then with probability at least `1 - σsq / τ ^ 2` the
ZSharp step from the noisy gradient gains at least `3/5` of the best first-order gain
`ρ * ‖s‖`, and at least as much as the SAM step. -/
theorem prob_zsharp_gain_ge [DecidableEq ι] {Λ : Type*} [DecidableEq Λ] (s : W ι)
    (ξ : Ω → W ι) (π : ι → Λ) (ρ Qp : ℝ) (S : Finset ι) {σsq τ : ℝ} (hρ : 0 ≤ ρ)
    (hτ : 0 < τ) (h_int : Integrable (fun ω => ‖ξ ω‖ ^ 2) ℙ)
    (h_var : 𝔼[fun ω => ‖ξ ω‖ ^ 2] ≤ σsq) (h_zero : ∀ j ∉ S, s j = 0)
    (h_gap : ∀ i ∈ S, 4 * τ + 2 * |blockMean s π (π i)| < |s i|)
    (h_count : ∀ i, ⌈Qp * ((fiber π (π i)).card : ℝ)⌉₊ =
      ((fiber π (π i)).filter (· ∉ S)).card) :
    1 - σsq / τ ^ 2 ≤ (ℙ : Measure Ω).real
      {ω | 3 / 5 * (ρ * ‖s‖) ≤ inner ℝ s (zsharpAscent (s + ξ ω) π ρ Qp) ∧
        inner ℝ s (samAscent (s + ξ ω) ρ) ≤ inner ℝ s (zsharpAscent (s + ξ ω) π ρ Qp)} := by
  refine (prob_noise_small_ge ξ hτ h_int h_var).trans
    (measureReal_mono fun ω (h_small : ‖ξ ω‖ < τ) => ?_)
  have h_noise (i : ι) : |ξ ω i| ≤ τ := (PiLp.norm_apply_le (ξ ω) i).trans h_small.le
  have h_ratio (i : ι) (hi : i ∈ S) : 4 * |ξ ω i| ≤ |s i| := by
    linarith [h_noise i, h_gap i hi, abs_nonneg (blockMean s π (π i))]
  have h_filter := filter_recovers_support s (ξ ω) π Qp S h_zero h_noise h_gap h_count
  have h_dir := (sparse_signal_bounds s (ξ ω) S h_zero h_ratio).1
  exact ⟨zsharpAscent_gain_ge s (ξ ω) π ρ Qp S hρ h_zero h_ratio h_filter,
    samAscent_gain_le_zsharpAscent_gain s _ π ρ Qp S hρ h_zero
      ((by positivity : 0 ≤ 3 / 4 * ‖s‖ ^ 2).trans h_dir) h_filter⟩

end LeanSharp
