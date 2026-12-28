/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.PercentileFilters

/-!
# Recovering a Sparse Signal

This module shows when the percentile filter keeps exactly the coordinates that carry
signal. The minibatch gradient is `s + ξ`, where the true gradient `s` vanishes outside a
set `S` and the noise `ξ` is small. The percentile has to match the size of `S`.

## Main definitions

* `supportMask`: the `0`/`1` mask of a set of coordinates.

## Main theorems

* `supportMask_isZeroOne`: the support mask is `0`/`1`-valued.
* `percentileTailMask_eq_supportMask`: the filter keeps exactly the signal set if
  its coordinates deviate more than the others of their layer and the percentile matches.
* `absDev_lt_of_signal_gap`: signal entries larger than `4 * τ` plus twice the layer mean
  deviate more than noise of size `τ`.
* `filter_recovers_support`: the two combined.
* `exists_signal_dropped`: a percentile too large for `S` always loses signal.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- The mean of a layer of entries bounded by `τ` is bounded by `τ`. -/
private lemma abs_blockMean_le (ξ : W ι) (π : ι → Λ) (l : Λ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h_noise : ∀ i, |ξ i| ≤ τ) : |blockMean ξ π l| ≤ τ := by
  change |(∑ i ∈ fiber π l, ξ i) / ((fiber π l).card : ℝ)| ≤ τ
  rw [abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hτ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ τ fun i _ => h_noise i).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

/-- **Signal Gap**: if `s` vanishes outside `S`, the noise is bounded by `τ` and every
signal entry exceeds `4 * τ` plus twice its layer's mean signal, then signal coordinates
deviate more than noise coordinates. -/
theorem absDev_lt_of_signal_gap (s ξ : W ι) (π : ι → Λ) (S : Finset ι) {τ : ℝ}
    (h_zero : ∀ j ∉ S, s j = 0) (h_noise : ∀ i, |ξ i| ≤ τ)
    (h_gap : ∀ i ∈ S, 4 * τ + 2 * |blockMean s π (π i)| < |s i|) :
    ∀ i ∈ S, ∀ j ∉ S, π j = π i → absDev (s + ξ) π j < absDev (s + ξ) π i := by
  intro i hi j hj h_same
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (h_noise i)
  have h_mean : blockMean (s + ξ) π (π i) = blockMean s π (π i) + blockMean ξ π (π i) := by
    change (∑ k ∈ fiber π (π i), (s k + ξ k)) / _ = _
    rw [Finset.sum_add_distrib, add_div]
    rfl
  have h_dev (k : ι) (hk : π k = π i) : absDev (s + ξ) π k =
      |s k + (ξ k - blockMean s π (π i) - blockMean ξ π (π i))| := by
    change |s k + ξ k - blockMean (s + ξ) π (π k)| = _
    rw [hk, h_mean]
    congr 1
    ring
  have h_rest (k : ι) : |ξ k - blockMean s π (π i) - blockMean ξ π (π i)| ≤
      2 * τ + |blockMean s π (π i)| := by
    have h1 := abs_sub (ξ k - blockMean s π (π i)) (blockMean ξ π (π i))
    have h2 := abs_sub (ξ k) (blockMean s π (π i))
    linarith [h_noise k, abs_blockMean_le ξ π (π i) hτ h_noise]
  rw [h_dev i rfl, h_dev j h_same, h_zero j hj, zero_add]
  have h_tri := abs_sub_abs_le_abs_sub (s i)
    (-(ξ i - blockMean s π (π i) - blockMean ξ π (π i)))
  rw [abs_neg, sub_neg_eq_add] at h_tri
  linarith [h_rest i, h_rest j, h_gap i hi]

variable [DecidableEq ι]

/-- The mask that keeps exactly the coordinates in `S`. -/
noncomputable def supportMask (S : Finset ι) : W ι :=
  WithLp.toLp 2 fun i => if i ∈ S then 1 else 0

omit [Fintype ι] in
/-- The support mask is `0`/`1`-valued. -/
theorem supportMask_isZeroOne (S : Finset ι) : IsZeroOneMask (supportMask S) := by
  intro i
  change (if i ∈ S then (1 : ℝ) else 0) = 0 ∨ (if i ∈ S then (1 : ℝ) else 0) = 1
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Exact Selection**: the percentile mask is the mask of `S` when, in every layer, the
coordinates of `S` deviate strictly more than the others and the percentile discards
exactly as many coordinates as lie outside `S`. -/
theorem percentileTailMask_eq_supportMask (g : W ι) (π : ι → Λ) (Qp : ℝ) (S : Finset ι)
    (h_sep : ∀ i ∈ S, ∀ j ∉ S, π j = π i → absDev g π j < absDev g π i)
    (h_count : ∀ i, ⌈Qp * ((fiber π (π i)).card : ℝ)⌉₊ =
      ((fiber π (π i)).filter (· ∉ S)).card) :
    percentileTailMask g π Qp = supportMask S := by
  have h_layer {k i : ι} (hk : k ∈ fiber π (π i)) : π k = π i := (Finset.mem_filter.mp hk).2
  ext i
  change (if _ then (1 : ℝ) else 0) = if i ∈ S then 1 else 0
  rw [h_count i]
  by_cases hi : i ∈ S
  · rw [if_pos hi, if_pos]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨hk_fib, hk_out⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk_fib, h_sep i hi k hk_out (h_layer hk_fib)⟩
  · rw [if_neg hi, if_neg]
    rw [not_le]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, hi⟩,
        fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)
    obtain ⟨hk_fib, hk_lt⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr
      ⟨hk_fib, fun hk_in => (h_sep k hk_in i hi (h_layer hk_fib).symm).not_gt hk_lt⟩

/-- **Support Recovery**: under the signal gap and a matching percentile, the filter keeps
exactly the signal coordinates, whatever the noise of size `τ` is. -/
theorem filter_recovers_support (s ξ : W ι) (π : ι → Λ) (Qp : ℝ) (S : Finset ι) {τ : ℝ}
    (h_zero : ∀ j ∉ S, s j = 0) (h_noise : ∀ i, |ξ i| ≤ τ)
    (h_gap : ∀ i ∈ S, 4 * τ + 2 * |blockMean s π (π i)| < |s i|)
    (h_count : ∀ i, ⌈Qp * ((fiber π (π i)).card : ℝ)⌉₊ =
      ((fiber π (π i)).filter (· ∉ S)).card) :
    percentileFilteredGradient (s + ξ) π Qp = hadamard (s + ξ) (supportMask S) := by
  rw [percentileFilteredGradient, percentileTailMask_eq_supportMask _ π Qp S
    (absDev_lt_of_signal_gap s ξ π S h_zero h_noise h_gap) h_count]

omit [DecidableEq ι] in
/-- **Too Much Filtering Loses Signal**: if the percentile leaves room for fewer
coordinates than a layer has in `S`, some coordinate of `S` is discarded, however strong
the signal is. -/
theorem exists_signal_dropped (g : W ι) (π : ι → Λ) {Qp : ℝ} (hQ1 : Qp ≤ 1) (S : Finset ι)
    (l : Λ) (h_layer : S ⊆ fiber π l)
    (h_room : (fiber π l).card < S.card + ⌈Qp * ((fiber π l).card : ℝ)⌉₊) :
    ∃ i ∈ S, i ∉ keptCoords g π Qp l ∧ i ∈ fiber π l := by
  by_contra! h_all
  have h_sub : S ⊆ keptCoords g π Qp l := fun i hi => by
    by_contra h_out
    exact h_all i hi h_out (h_layer hi)
  have h_card := Finset.card_le_card h_sub
  have h_sparse := percentile_mask_sparsity g π hQ1 l
  omega

end LeanSharp
