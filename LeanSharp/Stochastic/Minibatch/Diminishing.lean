/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Rate
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Minibatch ZSharp with Diminishing Schedules

This module removes the noise and perturbation floors of the constant-parameter rate by
letting the learning rate and the radius shrink. It is the analogue of Corollary 5 of
arXiv:2505.02369 for the update the algorithm performs.

## Main theorems

* `frequently_lt_of_summable_mul`: weights with a divergent sum force small terms.
* `minibatchPenalty_nonneg`, `minibatchPenalty_le_abs`, `summable_minibatchPenalty`: the
  accumulated one-step constants are finite under diminishing schedules.
* `minibatch_summable_gradient`: the weighted squared gradient norms are summable.
* `minibatch_frequently_small_gradient`: the expected squared gradient norm falls below
  every positive level infinitely often.
* `minibatch_liminf_gradient`: its limit inferior is zero.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory Filter

/-- **Divergent Weights**: if `∑ η a` converges but `∑ η` diverges, with both sequences
nonnegative, then `a` is below any positive level infinitely often. -/
theorem frequently_lt_of_summable_mul {η a : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (h_sum : Summable fun t => η t * a t) (h_div : ¬ Summable η) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, a t < ε := by
  intro h_ev
  refine h_div (Summable.of_norm_bounded_eventually_nat (h_sum.mul_left ε⁻¹) ?_)
  filter_upwards [h_ev] with t ht
  rw [Real.norm_of_nonneg (hη t), inv_mul_eq_div, le_div_iff₀ hε]
  exact mul_le_mul_of_nonneg_left (not_lt.mp ht) (hη t)

/-- The one-step constant is nonnegative for a nonnegative variance bound. -/
lemma minibatchPenalty_nonneg {K σsq η : ℝ} (ρ : ℝ) (hK : 0 ≤ K) (hσ : 0 ≤ σsq)
    (hη : 0 ≤ η) : 0 ≤ minibatchPenalty K σsq η ρ := by
  unfold minibatchPenalty
  positivity

/-- Replacing the variance bound by its absolute value only weakens the constant. -/
lemma minibatchPenalty_le_abs {K : ℝ} (σsq η ρ : ℝ) (hK : 0 ≤ K) :
    minibatchPenalty K σsq η ρ ≤ minibatchPenalty K |σsq| η ρ := by
  have h_abs := mul_le_mul_of_nonneg_left (le_abs_self σsq) (mul_nonneg hK (sq_nonneg η))
  unfold minibatchPenalty
  linarith

/-- **Finite Total Penalty**: the one-step constants are summable when `∑ η²` and
`∑ η ρ²` are. -/
lemma summable_minibatchPenalty (K σsq : ℝ) {η ρ : ℕ → ℝ}
    (h_sq : Summable fun t => η t ^ 2) (h_rad : Summable fun t => η t * ρ t ^ 2) :
    Summable fun t => minibatchPenalty K σsq (η t) (ρ t) := by
  refine ((h_sq.mul_left (K * σsq)).add (h_rad.mul_left (3 / 2 * K ^ 2))).congr fun t => ?_
  unfold minibatchPenalty
  ring

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 : W ι} {η ρ : ℕ → ℝ}
variable {π : ι → Λ} {Qp σsq : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Summable Gradients**: if $\sum\eta_t^2$ and $\sum\eta_t\rho_t^2$ converge, then so
does $\sum\eta_t E\|\nabla L(w_t)\|^2$. -/
theorem minibatch_summable_gradient
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2)
    (h_bdd : BddBelow (Set.range L.toFun))
    (h_sq : Summable fun t => η t ^ 2) (h_rad : Summable fun t => η t * ρ t ^ 2) :
    Summable fun t => η t *
      𝔼[fun ω => ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2] := by
  let P (t : ℕ) : ℝ := minibatchPenalty L.smoothness |σsq| (η t) (ρ t)
  have hK : 0 ≤ (L.smoothness : ℝ) := L.smoothness.coe_nonneg
  have hP_sum : Summable P := summable_minibatchPenalty _ _ h_sq h_rad
  have hP_nonneg (t : ℕ) : 0 ≤ P t := minibatchPenalty_nonneg _ hK (abs_nonneg _) (hη t)
  refine summable_of_sum_range_le (c := 4 *
    (L.toFun w0 - sInf (Set.range L.toFun) + ∑' t, P t)) (fun t => mul_nonneg (hη t)
      (integral_nonneg fun ω => sq_nonneg _)) fun T => ?_
  have h_partial := minibatch_sum_descent h hη hρ h_tight h_bdd T
  have h_total := (Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) =>
    minibatchPenalty_le_abs σsq (η t) (ρ t) hK).trans
    (hP_sum.sum_le_tsum (Finset.range T) fun t _ => hP_nonneg t)
  simp only [div_mul_eq_mul_div] at h_partial
  rw [← Finset.sum_div] at h_partial
  linarith

/-- **Infinitely Often Near-Critical**: if moreover $\sum\eta_t$ diverges, then
$E\|\nabla L(w_t)\|^2 < \varepsilon$ for infinitely many `t`, for every `ε > 0`. -/
theorem minibatch_frequently_small_gradient
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2)
    (h_bdd : BddBelow (Set.range L.toFun)) (h_div : ¬ Summable η)
    (h_sq : Summable fun t => η t ^ 2) (h_rad : Summable fun t => η t * ρ t ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop,
      𝔼[fun ω => ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2] < ε :=
  frequently_lt_of_summable_mul hη
    (minibatch_summable_gradient h hη hρ h_tight h_bdd h_sq h_rad) h_div hε

/-- **Diminishing-Schedule Convergence**: under the same conditions,
$\liminf_t E\|\nabla L(w_t)\|^2 = 0$. No floor remains, because both the step size and
the perturbation radius are damped. -/
theorem minibatch_liminf_gradient
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2)
    (h_bdd : BddBelow (Set.range L.toFun)) (h_div : ¬ Summable η)
    (h_sq : Summable fun t => η t ^ 2) (h_rad : Summable fun t => η t * ρ t ^ 2) :
    liminf (fun t => 𝔼[fun ω =>
      ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2]) atTop = 0 := by
  have h_nonneg (t : ℕ) : 0 ≤ 𝔼[fun ω =>
      ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2] :=
    integral_nonneg fun ω => sq_nonneg _
  have h_freq {ε : ℝ} (hε : 0 < ε) :=
    minibatch_frequently_small_gradient h hη hρ h_tight h_bdd h_div h_sq h_rad hε
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le ((h_freq hε).mono fun t ht => ht.le)
      (isBoundedUnder_of ⟨0, h_nonneg⟩)
  · exact le_liminf_of_le
      (IsCoboundedUnder.of_frequently_le ((h_freq one_pos).mono fun t ht => ht.le))
      (Eventually.of_forall h_nonneg)

end LeanSharp
