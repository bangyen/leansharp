/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Theory.SparseSignal
import Tests.Theory.MinibatchNoise

/-!
# Sparse Signal Tests

This module exists to instantiate the results on when filtering helps with concrete
signals and genuinely random noise.

## Theorems

* `coin_spike_zsharp_gain`: with coin-flip noise ZSharp keeps `3/5` of the best gain almost
  surely.
* `coin_spike_probability`: the same example through the second-moment bound.
-/

namespace LeanSharp.Tests

open ProbabilityTheory MeasureTheory

/-- In high enough dimension SAM keeps at most a tenth of the best gain while
ZSharp keeps `3/5`; the theorem supplies such a dimension for every fraction. -/
example : ∃ (n : ℕ) (Qp : ℝ), ∀ (ξ : W (Fin 2 ⊕ Fin n)) (ρ : ℝ),
    (∀ i, |ξ i| = 1) → 0 ≤ ρ →
      inner ℝ (twoSpikeSignal n) (samAscent (twoSpikeSignal n + ξ) ρ) ≤
          1 / 10 * (ρ * ‖twoSpikeSignal n‖) ∧
        3 / 5 * (ρ * ‖twoSpikeSignal n‖) ≤ inner ℝ (twoSpikeSignal n)
          (zsharpAscent (twoSpikeSignal n + ξ) (fun _ => ()) ρ Qp) :=
  exists_dimension_free_advantage (by norm_num)

/-- **A Mismatched Percentile**: ten coordinates carry two spikes, but the filter drops only
half of them, so three noise coordinates survive. The gain is still bounded below. -/
example (ξ : W (Fin 2 ⊕ Fin 8)) (ρ : ℝ) (hρ : 0 ≤ ρ) (h_noise : ∀ i, |ξ i| ≤ 1) :
    ρ * (3 * ‖twoSpikeSignal 8‖ ^ 2) / (5 * ‖twoSpikeSignal 8‖ + 4 * (1 * √(3 : ℕ))) ≤
      inner ℝ (twoSpikeSignal 8) (zsharpAscent (twoSpikeSignal 8 + ξ) (fun _ => ()) ρ
        (1 / 2)) := by
  have h_mean : blockMean (twoSpikeSignal 8) (fun _ => ()) () = 0 := by
    rw [blockMean_const, vectorMean]
    change (∑ i, (Sum.elim ![5, -5] fun _ => 0 : Fin 2 ⊕ Fin 8 → ℝ) i) / _ = 0
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    change ((5 : ℝ) + -5 + ∑ _j : Fin 8, (0 : ℝ)) / _ = 0
    rw [Finset.sum_const_zero, add_neg_cancel, add_zero, zero_div]
  have h_card : (spikeSupport 8).card = 2 := by decide
  have h_total : Fintype.card (Fin 2 ⊕ Fin 8) = 10 := by decide
  have h_ceil : ⌈(1 / 2 : ℝ) * (Fintype.card (Fin 2 ⊕ Fin 8) : ℝ)⌉₊ = 5 := by
    rw [h_total, show (1 / 2 : ℝ) * ((10 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast]
  refine mild_filter_gain_ge _ ξ ρ (1 / 2) (spikeSupport 8) 3 hρ zero_le_one (by norm_num)
    (fun h => ?_) (twoSpikeSignal_zero 8) h_noise (fun i hi => ?_) ?_ ?_
  · have h_coord : (5 : ℝ) = 0 := congrArg (fun v : W (Fin 2 ⊕ Fin 8) => v (Sum.inl 0)) h
    norm_num at h_coord
  · rw [abs_twoSpikeSignal 8 i hi, h_mean, abs_zero]
    norm_num
  · rw [h_ceil, h_card, h_total]
    norm_num
  · rw [h_ceil, h_card, h_total]

/-- **Pathwise With Coin Flips**: for noise `±v` with `|v i| ≤ 1`, every flip sequence
gives ZSharp at least `3/5` of the best first-order gain. -/
theorem coin_spike_zsharp_gain (n : ℕ) (v : W (Fin 2 ⊕ Fin n)) (h_v : ∀ i, |v i| ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ᵐ ω : ℕ → Bool, 3 / 5 * (ρ * ‖twoSpikeSignal n‖) ≤ inner ℝ (twoSpikeSignal n)
      (zsharpAscent (twoSpikeSignal n + coinSign (ω 0) • v) (fun _ => ()) ρ
        ((n : ℝ) / (n + 2))) := by
  refine Filter.Eventually.of_forall fun ω => ?_
  have h_noise (i : Fin 2 ⊕ Fin n) : |(coinSign (ω 0) • v) i| ≤ 1 := by
    change |coinSign (ω 0) * v i| ≤ 1
    have h_sign : |coinSign (ω 0)| = 1 := by
      cases ω 0
      · exact (abs_neg 1).trans abs_one
      · exact abs_one
    rw [abs_mul, h_sign, one_mul]
    exact h_v i
  refine zsharpAscent_gain_ge _ _ _ ρ _ (spikeSupport n) hρ (twoSpikeSignal_zero n)
    (fun i hi => ?_) (twoSpikeSignal_filter n _ h_noise)
  rw [abs_twoSpikeSignal n i hi]
  linarith [h_noise i]

/-- **Second-Moment Bound With Coin Flips**: the noise `±v` has second moment `‖v‖²`, so it
is smaller than `τ` with probability at least `1 - ‖v‖² / τ²`. -/
theorem coin_spike_probability (n : ℕ) (v : W (Fin 2 ⊕ Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    1 - ‖v‖ ^ 2 / τ ^ 2 ≤
      (ℙ : Measure (ℕ → Bool)).real {ω | ‖coinSign (ω 0) • v‖ < τ} := by
  have h_norm (ω : ℕ → Bool) : ‖coinSign (ω 0) • v‖ = ‖v‖ := by
    cases h : ω 0 <;> simp only [coinSign, if_true, Bool.false_eq_true, if_false, neg_smul,
      one_smul, norm_neg]
  refine prob_noise_small_ge (fun ω : ℕ → Bool => coinSign (ω 0) • v) hτ ?_ ?_
  · simp only [h_norm]
    exact integrable_const _
  · simp only [h_norm]
    rw [integral_const, probReal_univ, one_smul]

end LeanSharp.Tests
