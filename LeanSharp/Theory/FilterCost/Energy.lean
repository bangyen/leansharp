/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.PercentileFilters

/-!
# How Much Gradient the Filter Keeps

This module bounds the energy that survives the percentile filter. The filter ranks
coordinates by distance from the layer mean, not by size. If the mean is zero the two
rankings agree and the kept coordinates hold at least their proportional share of the
energy. Otherwise no bound in terms of $Q_p$ is possible.

## Main definitions

* `outlierGradient`: a layer of ones with a single coordinate `δ`.

## Main theorems

* `absDev_le_of_not_kept`: discarded coordinates deviate no more than kept ones.
* `kept_energy_ge_of_mean_zero`: a layer of mean zero keeps its proportional share.
* `filtered_outlierGradient`: the filter keeps only the outlier `δ`.
* `exists_filtered_norm_le`: for every $Q_p \in (0, 1)$ the kept fraction of the norm can
  be arbitrarily small without the filter's fallback applying.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- **Rank Monotonicity**: within a layer, a discarded coordinate deviates from the mean
no more than any kept one. -/
lemma absDev_le_of_not_kept (g : W ι) (π : ι → Λ) (Qp : ℝ) (l : Λ) {i j : ι}
    (hi : i ∈ keptCoords g π Qp l) (hj : j ∈ fiber π l) (hj' : j ∉ keptCoords g π Qp l) :
    absDev g π j ≤ absDev g π i := by
  by_contra h_lt
  rw [not_le] at h_lt
  obtain ⟨hi_fib, hi_rank⟩ := Finset.mem_filter.mp hi
  have h_layer (k : ι) (hk : k ∈ fiber π l) : π k = l := (Finset.mem_filter.mp hk).2
  refine hj' (Finset.mem_filter.mpr ⟨hj, ?_⟩)
  rw [h_layer i hi_fib] at hi_rank
  rw [h_layer j hj]
  refine hi_rank.trans (Finset.card_le_card fun k hk => ?_)
  obtain ⟨hk_fib, hk_lt⟩ := Finset.mem_filter.mp hk
  rw [h_layer i hi_fib] at hk_fib
  exact Finset.mem_filter.mpr ⟨by rwa [h_layer j hj], hk_lt.trans h_lt⟩

/-- **Proportional Share**: in a layer of mean zero, the kept coordinates hold at least
the fraction `kept / n` of the layer's energy. -/
theorem kept_energy_ge_of_mean_zero (g : W ι) (π : ι → Λ) (Qp : ℝ) (l : Λ)
    (h_mean : blockMean g π l = 0) :
    ((keptCoords g π Qp l).card : ℝ) * ∑ i ∈ fiber π l, g i ^ 2 ≤
      ((fiber π l).card : ℝ) * ∑ i ∈ keptCoords g π Qp l, g i ^ 2 := by
  classical
  have h_sub : keptCoords g π Qp l ⊆ fiber π l := Finset.filter_subset _ _
  have h_dev (k : ι) (hk : k ∈ fiber π l) : absDev g π k = |g k| := by
    unfold absDev
    rw [(Finset.mem_filter.mp hk).2, h_mean, sub_zero]
    rfl
  have h_pair : ∑ i ∈ keptCoords g π Qp l, ∑ j ∈ fiber π l \ keptCoords g π Qp l, g j ^ 2 ≤
      ∑ i ∈ keptCoords g π Qp l, ∑ _j ∈ fiber π l \ keptCoords g π Qp l, g i ^ 2 := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj_fib, hj_out⟩ := Finset.mem_sdiff.mp hj
    have h_le := absDev_le_of_not_kept g π Qp l hi hj_fib hj_out
    rw [h_dev j hj_fib, h_dev i (h_sub hi)] at h_le
    exact sq_le_sq.mpr h_le
  simp only [Finset.sum_const, nsmul_eq_mul] at h_pair
  rw [← Finset.mul_sum] at h_pair
  have h_card : ((fiber π l \ keptCoords g π Qp l).card : ℝ) +
      ((keptCoords g π Qp l).card : ℝ) = ((fiber π l).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card h_sub
  rw [← Finset.sum_sdiff h_sub, ← h_card]
  linarith

/-- A layer whose coordinates all equal one, except for a single coordinate `δ`. -/
noncomputable def outlierGradient (n : ℕ) (δ : ℝ) : W (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons δ fun _ => 1)

/-- The filter keeps only the outlier of `outlierGradient`, however small it is: the
outlier is the coordinate farthest from the mean. -/
theorem filtered_outlierGradient {n : ℕ} (hn : 2 ≤ n) {δ Qp : ℝ} (hδ : δ < 1)
    (hQ0 : 0 < Qp) (hQ1 : Qp * (n + 1) ≤ n) :
    percentileFilteredGradient (outlierGradient n δ) (fun _ => ()) Qp =
      EuclideanSpace.single 0 δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set g := outlierGradient n δ
  set π : Fin (n + 1) → Unit := fun _ => ()
  have h_mean : blockMean g π () = (δ + n) / (n + 1) := by
    rw [blockMean_const, vectorMean]
    change (∑ i, (Fin.cons δ fun _ => 1 : Fin (n + 1) → ℝ) i) / _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  have h_gap : 0 < (1 - δ) / (n + 1) := div_pos (by linarith) (by positivity)
  have h_dev_zero : absDev g π 0 = n * ((1 - δ) / (n + 1)) := by
    change |δ - blockMean g π ()| = _
    rw [h_mean, show δ - (δ + n) / (n + 1) = -(n * ((1 - δ) / (n + 1))) by field_simp; ring,
      abs_neg, abs_of_pos (by positivity)]
  have h_dev_succ (i : Fin n) : absDev g π i.succ = (1 - δ) / (n + 1) := by
    change |1 - blockMean g π ()| = _
    rw [h_mean, show 1 - (δ + n) / (n + 1) = (1 - δ) / (n + 1) by field_simp; ring,
      abs_of_pos h_gap]
  have h_fiber : fiber π () = Finset.univ := fiber_const ()
  have h_below_zero : n ≤ (strictlyBelow g π 0).card := by
    calc n = (Finset.univ.image (Fin.succ : Fin n → Fin (n + 1))).card := by
          rw [Finset.card_image_of_injective _ (Fin.succ_injective n), Finset.card_univ,
            Fintype.card_fin]
      _ ≤ _ := by
          refine Finset.card_le_card fun k hk => ?_
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
          refine Finset.mem_filter.mpr ⟨h_fiber ▸ Finset.mem_univ _, ?_⟩
          rw [h_dev_succ, h_dev_zero]
          exact lt_mul_of_one_lt_left h_gap (by linarith)
  have h_below_succ (i : Fin n) : (strictlyBelow g π i.succ).card = 0 := by
    rw [Finset.card_eq_zero, strictlyBelow, Finset.filter_eq_empty_iff]
    intro k _
    rw [h_dev_succ, not_lt]
    refine Fin.cases ?_ (fun j => (h_dev_succ j).ge) k
    rw [h_dev_zero]
    exact le_mul_of_one_le_left h_gap.le (by linarith)
  have h_card : ((fiber π ()).card : ℝ) = n + 1 := by
    rw [h_fiber, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ext k
  change g k * (if ⌈Qp * ((fiber π ()).card : ℝ)⌉₊ ≤ (strictlyBelow g π k).card
    then (1 : ℝ) else 0) = _
  rw [h_card]
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [if_pos ((Nat.ceil_le.mpr hQ1).trans h_below_zero), mul_one,
      EuclideanSpace.single_apply, if_pos rfl]
    rfl
  · rw [if_neg, mul_zero, EuclideanSpace.single_apply, if_neg (Fin.succ_ne_zero i)]
    rw [h_below_succ, not_le, Nat.ceil_pos]
    positivity

/-- **No Bound From the Percentile Alone**: for every $Q_p \in (0, 1)$ and every `c > 0`
some gradient is filtered to a nonzero vector with at most the fraction `c` of its norm. -/
theorem exists_filtered_norm_le {Qp c : ℝ} (hQ0 : 0 < Qp) (hQ1 : Qp < 1) (hc : 0 < c) :
    ∃ (n : ℕ) (g : W (Fin (n + 1))),
      0 < ‖percentileFilteredGradient g (fun _ => ()) Qp‖ ∧
        ‖percentileFilteredGradient g (fun _ => ()) Qp‖ ≤ c * ‖g‖ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (Qp / (1 - Qp))
  have h_pos : 0 < 1 - Qp := by linarith
  have h_size : Qp * (((m + 2 : ℕ) : ℝ) + 1) ≤ ((m + 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ h_pos] at hm
    push_cast
    linarith
  set δ := min c (1 / 2) with hδ
  have hδ_pos : 0 < δ := lt_min hc (by norm_num)
  have hδ_lt : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨m + 2, outlierGradient (m + 2) δ, ?_⟩
  have h_one : 1 ≤ ‖outlierGradient (m + 2) δ‖ := by
    have h_coord := PiLp.norm_apply_le (outlierGradient (m + 2) δ) (Fin.succ 0)
    rwa [show outlierGradient (m + 2) δ (Fin.succ 0) = 1 from rfl, norm_one] at h_coord
  rw [filtered_outlierGradient (by omega) hδ_lt hQ0 h_size, EuclideanSpace.norm_single,
    Real.norm_of_nonneg hδ_pos.le]
  exact ⟨hδ_pos, (min_le_left _ _).trans (le_mul_of_one_le_right hc.le h_one)⟩

end LeanSharp
