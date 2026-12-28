/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.SparseSignal.Alignment

/-!
# A Dimension-Free Advantage for Filtering

This module gives a family of problems on which SAM's ascent direction becomes useless as
the dimension grows and ZSharp's does not. The true gradient has two entries, `5` and `-5`.
The minibatch gradient adds `±1` to every coordinate. The result holds for every choice of
signs, so it holds for random ones with probability one.

## Main definitions

* `twoSpikeSignal`: the true gradient, two spikes followed by `n` zeros.
* `spikeSupport`: the two spike coordinates.

## Main theorems

* `twoSpikeSignal_zero`, `abs_twoSpikeSignal`: the values of the signal.
* `twoSpikeSignal_filter`: at `Q_p = n / (n + 2)` the filter keeps exactly the spikes.
* `twoSpike_sam_gain_le`: SAM's gain is at most `125 * ρ / (2 * √n)`.
* `exists_dimension_free_advantage`: for every `c > 0` there is a dimension in which SAM
  gains at most `c * ρ * ‖s‖` and ZSharp at least `3/5 * ρ * ‖s‖`.
-/

namespace LeanSharp

/-- The true gradient: spikes `5` and `-5`, then `n` zeros. -/
noncomputable def twoSpikeSignal (n : ℕ) : W (Fin 2 ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim ![5, -5] fun _ => 0)

/-- The coordinates of the two spikes. -/
def spikeSupport (n : ℕ) : Finset (Fin 2 ⊕ Fin n) :=
  Finset.univ.filter fun i => i.isLeft

/-- The signal vanishes outside the two spikes. -/
lemma twoSpikeSignal_zero (n : ℕ) : ∀ j ∉ spikeSupport n, twoSpikeSignal n j = 0 := by
  rintro (j | j) hj
  · exact absurd (show Sum.inl j ∈ spikeSupport n from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hj
  · rfl

/-- Both spikes have size five. -/
lemma abs_twoSpikeSignal (n : ℕ) : ∀ i ∈ spikeSupport n, |twoSpikeSignal n i| = 5 := by
  rintro (i | i) hi
  · change |(![5, -5] : Fin 2 → ℝ) i| = 5
    fin_cases i
    · exact abs_of_pos (by norm_num)
    · change |(-5 : ℝ)| = 5
      norm_num
  · exact absurd (Finset.mem_filter.mp hi).2 Bool.false_ne_true

/-- **Recovery at the Matching Percentile**: whatever the signs of the noise, the filter
keeps exactly the two spikes. -/
theorem twoSpikeSignal_filter (n : ℕ) (ξ : W (Fin 2 ⊕ Fin n)) (h_noise : ∀ i, |ξ i| ≤ 1) :
    percentileFilteredGradient (twoSpikeSignal n + ξ) (fun _ => ()) ((n : ℝ) / (n + 2)) =
      hadamard (twoSpikeSignal n + ξ) (supportMask (spikeSupport n)) := by
  refine filter_recovers_support _ ξ _ _ _ (twoSpikeSignal_zero n) h_noise ?_ ?_
  · intro i hi
    have h_mean : blockMean (twoSpikeSignal n) (fun _ => ()) () = 0 := by
      rw [blockMean_const, vectorMean]
      change (∑ i, (Sum.elim ![5, -5] fun _ => 0 : Fin 2 ⊕ Fin n → ℝ) i) / _ = 0
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.sum_const_zero]
      norm_num
    rw [abs_twoSpikeSignal n i hi, h_mean]
    norm_num
  · intro i
    rw [fiber_const]
    have h_out : (Finset.univ.filter (· ∉ spikeSupport n)).card = n := by
      have h_eq : Finset.univ.filter (· ∉ spikeSupport n) =
          Finset.univ.image (Sum.inr : Fin n → Fin 2 ⊕ Fin n) := by
        ext (j | j)
        · refine iff_of_false (fun h => (Finset.mem_filter.mp h).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)) fun h => ?_
          obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
          exact Sum.inr_ne_inl hk
        · exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => Bool.false_ne_true (Finset.mem_filter.mp h).2⟩)
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [h_eq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    rw [h_out, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h_mul : (n : ℝ) / (n + 2) * ((2 + n : ℕ) : ℝ) = n := by
      push_cast
      field_simp
      ring
    rw [h_mul, Nat.ceil_natCast]

private lemma norm_sq_twoSpikeSignal (n : ℕ) : ‖twoSpikeSignal n‖ ^ 2 = 50 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i, ‖(Sum.elim ![5, -5] fun _ => 0 : Fin 2 ⊕ Fin n → ℝ) i‖ ^ 2 = 50
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_zero, Real.norm_eq_abs, sq_abs]
  norm_num

/-- **SAM's Gain Vanishes**: with unit noise on every coordinate, the SAM step gains at
most `125 * ρ / (2 * √n)` along the true gradient. -/
theorem twoSpike_sam_gain_le {n : ℕ} (hn : 0 < n) (ξ : W (Fin 2 ⊕ Fin n)) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (h_noise : ∀ i, |ξ i| = 1) :
    inner ℝ (twoSpikeSignal n) (samAscent (twoSpikeSignal n + ξ) ρ) ≤
      125 * ρ / (2 * √n) := by
  have h_sqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h_norm : √(n : ℝ) ≤ ‖twoSpikeSignal n + ξ‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have h_tail : ∑ j : Fin n, ‖(twoSpikeSignal n + ξ) (Sum.inr j)‖ ^ 2 = n := by
      have h_one (j : Fin n) : ‖(twoSpikeSignal n + ξ) (Sum.inr j)‖ ^ 2 = 1 := by
        change |0 + ξ (Sum.inr j)| ^ 2 = 1
        rw [zero_add, h_noise, one_pow]
      simp only [h_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [h_tail]
    exact le_add_of_nonneg_left (by positivity)
  refine (samAscent_gain_le _ ξ ρ (spikeSupport n) hρ h_sqrt h_norm (twoSpikeSignal_zero n)
    fun i hi => ?_).trans (le_of_eq ?_)
  · rw [abs_twoSpikeSignal n i hi, h_noise]
    norm_num
  · rw [norm_sq_twoSpikeSignal]
    field_simp
    ring

/-- **Dimension-Free Advantage**: for every `c > 0` there is a dimension and a percentile
such that, for all signs of the unit noise, SAM gains at most the fraction `c` of the best
first-order gain `ρ * ‖s‖` and ZSharp gains at least the fraction `3/5`. -/
theorem exists_dimension_free_advantage {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (Qp : ℝ), ∀ (ξ : W (Fin 2 ⊕ Fin n)) (ρ : ℝ), (∀ i, |ξ i| = 1) → 0 ≤ ρ →
      inner ℝ (twoSpikeSignal n) (samAscent (twoSpikeSignal n + ξ) ρ) ≤
          c * (ρ * ‖twoSpikeSignal n‖) ∧
        3 / 5 * (ρ * ‖twoSpikeSignal n‖) ≤
          inner ℝ (twoSpikeSignal n)
            (zsharpAscent (twoSpikeSignal n + ξ) (fun _ => ()) ρ Qp) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((125 / (2 * c)) ^ 2)
  refine ⟨m + 1, ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 2), fun ξ ρ h_noise hρ => ⟨?_, ?_⟩⟩
  · refine (twoSpike_sam_gain_le (Nat.succ_pos m) ξ ρ hρ h_noise).trans ?_
    have h_root : 125 / (2 * c) ≤ √((m + 1 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (hm.trans (Nat.cast_le.mpr (Nat.le_succ m)))
    have h_pos : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h_one : 1 ≤ ‖twoSpikeSignal (m + 1)‖ :=
      le_of_sq_le_sq (by rw [norm_sq_twoSpikeSignal]; norm_num) (norm_nonneg _)
    rw [div_le_iff₀ (by positivity)] at h_root ⊢
    have h_scale := mul_le_mul_of_nonneg_left h_one
      (by positivity : 0 ≤ c * ρ * (2 * √((m + 1 : ℕ) : ℝ)))
    linarith [mul_le_mul_of_nonneg_left h_root hρ]
  · refine zsharpAscent_gain_ge _ ξ _ ρ _ (spikeSupport (m + 1)) hρ
      (twoSpikeSignal_zero _) (fun i hi => ?_)
      (twoSpikeSignal_filter _ ξ fun i => (h_noise i).le)
    rw [abs_twoSpikeSignal _ i hi, h_noise]
    norm_num

end LeanSharp
