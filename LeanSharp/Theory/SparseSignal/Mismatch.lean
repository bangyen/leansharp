/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.SparseSignal.Alignment

/-!
# A Percentile That Does Not Match the Signal

Exact support recovery needs the percentile to discard as many coordinates as carry no
signal. This module bounds the loss when it does not. A percentile that is too small keeps
the whole signal and some noise. One that is too large removes all the noise and some
signal. The gain degrades gradually in both directions.

## Main theorems

* `mask_eq_one_of_mild`: a percentile that is not too large keeps every signal coordinate.
* `mask_eq_zero_of_harsh`: a percentile that is not too small removes every noise
  coordinate.
* `masked_gain_ge`: the gain in terms of the signal and the noise that are kept.
* `kept_noise_le`: with bounded noise the kept noise is at most `τ * √k`, where `k` is the
  number of surplus coordinates.
* `mild_filter_gain_ge`: the resulting bound for a percentile that is too small.
* `harsh_filter_gain_ge`: the resulting bound for a percentile that is too large.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- **Mild Filters Keep the Signal**: if the percentile discards at most as many
coordinates of a layer as lie outside `S`, every coordinate of `S` in it survives. -/
theorem mask_eq_one_of_mild (g : W ι) (π : ι → Λ) (Qp : ℝ) (S : Finset ι) [DecidableEq ι]
    (h_sep : ∀ i ∈ S, ∀ j ∉ S, π j = π i → absDev g π j < absDev g π i) {i : ι} (hi : i ∈ S)
    (h_mild : ⌈Qp * ((fiber π (π i)).card : ℝ)⌉₊ ≤
      ((fiber π (π i)).filter (· ∉ S)).card) :
    percentileTailMask g π Qp i = 1 := by
  refine if_pos (h_mild.trans (Finset.card_le_card fun k hk => ?_))
  obtain ⟨hk_fib, hk_out⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr
    ⟨hk_fib, h_sep i hi k hk_out (Finset.mem_filter.mp hk_fib).2⟩

/-- **Harsh Filters Remove the Noise**: if the percentile discards at least as many
coordinates of a layer as lie outside `S`, none of those survives. -/
theorem mask_eq_zero_of_harsh (g : W ι) (π : ι → Λ) (Qp : ℝ) (S : Finset ι) [DecidableEq ι]
    (h_sep : ∀ i ∈ S, ∀ j ∉ S, π j = π i → absDev g π j < absDev g π i) {j : ι} (hj : j ∉ S)
    (h_harsh : ((fiber π (π j)).filter (· ∉ S)).card ≤
      ⌈Qp * ((fiber π (π j)).card : ℝ)⌉₊) :
    percentileTailMask g π Qp j = 0 := by
  refine if_neg (not_le.mpr (lt_of_lt_of_le (Finset.card_lt_card ?_) h_harsh))
  refine Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, hj⟩,
      fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  obtain ⟨hk_fib, hk_lt⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hk_fib, fun hk_in =>
    (h_sep k hk_in j hj (Finset.mem_filter.mp hk_fib).2.symm).not_gt hk_lt⟩

variable [DecidableEq ι]

/-- **Gain From an Imperfect Filter**: let `m` be the percentile mask. If the kept signal
`s ⊙ m` has norm `x > 0` and the kept noise outside `S` has norm at most `ν`, the ZSharp step
gains at least `ρ * 3 * x² / (5 * x + 4 * ν)` along the true gradient. -/
theorem masked_gain_ge (s ξ : W ι) (π : ι → Λ) (ρ Qp : ℝ) (S : Finset ι) {ν : ℝ}
    (hρ : 0 ≤ ρ) (h_zero : ∀ j ∉ S, s j = 0) (h_ratio : ∀ i ∈ S, 4 * |ξ i| ≤ |s i|)
    (h_kept : 0 < ‖hadamard s (percentileTailMask (s + ξ) π Qp)‖)
    (h_noise : ‖hadamard (percentileFilteredGradient (s + ξ) π Qp) (supportMask Sᶜ)‖ ≤ ν) :
    ρ * (3 * ‖hadamard s (percentileTailMask (s + ξ) π Qp)‖ ^ 2) /
        (5 * ‖hadamard s (percentileTailMask (s + ξ) π Qp)‖ + 4 * ν) ≤
      inner ℝ s (zsharpAscent (s + ξ) π ρ Qp) := by
  set m := percentileTailMask (s + ξ) π Qp with hm
  have hm_bin : IsZeroOneMask m := percentileTailMask_isZeroOne _ π Qp
  set f := percentileFilteredGradient (s + ξ) π Qp with hf
  have h_f : f = hadamard s m + hadamard ξ m := by
    ext i
    exact add_mul (s i) (ξ i) (m i)
  obtain ⟨h_low, -, h_signal⟩ := sparse_signal_bounds (hadamard s m) (hadamard ξ m) S
    (fun j hj => by change s j * m j = 0; rw [h_zero j hj, zero_mul])
    (fun i hi => by
      change 4 * |ξ i * m i| ≤ |s i * m i|
      rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h_ratio i hi) (abs_nonneg _))
  rw [← h_f] at h_low h_signal
  have h_inner : inner ℝ s f = inner ℝ (hadamard s m) f := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (s + ξ) i * m i * s i = (s + ξ) i * m i * (s i * m i)
    rcases hm_bin i with h | h <;> change m i = _ at h <;> rw [h] <;> ring
  have h_split : f = hadamard f (supportMask S) + hadamard f (supportMask Sᶜ) := by
    ext i
    change f i = f i * (if i ∈ S then 1 else 0) + f i * (if i ∈ Sᶜ then 1 else 0)
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_neg (fun h => Finset.mem_compl.mp h hi), mul_one, mul_zero, add_zero]
    · rw [if_neg hi, if_pos (Finset.mem_compl.mpr hi), mul_one, mul_zero, zero_add]
  have h_norm : ‖f‖ ≤ 5 / 4 * ‖hadamard s m‖ + ν := by
    have h_tri := norm_add_le (hadamard f (supportMask S)) (hadamard f (supportMask Sᶜ))
    rw [← h_split] at h_tri
    linarith
  have h_pos : 0 < ‖f‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [h, inner_zero_right] at h_low
    linarith [pow_pos h_kept 2]
  have h_den : 0 < 5 * ‖hadamard s m‖ + 4 * ν := by linarith
  simp only [zsharpAscent, ← hf, if_neg h_pos.ne', inner_smul_right]
  rw [h_inner, div_mul_eq_mul_div, div_le_div_iff₀ h_den h_pos]
  have h1 := mul_le_mul_of_nonneg_left h_norm
    (by positivity : 0 ≤ ρ * (3 * ‖hadamard s m‖ ^ 2))
  have h2 := mul_le_mul_of_nonneg_left h_low
    (mul_nonneg hρ h_den.le)
  linarith

/-- **Kept Noise**: in a single layer, if all of `S` survives and the noise is bounded by
`τ`, the noise that survives has norm at most `τ * √k`, where `k` counts the coordinates
kept beyond `S`. -/
theorem kept_noise_le (s ξ : W ι) (Qp : ℝ) (S : Finset ι) {τ : ℝ} (k : ℕ) (hτ : 0 ≤ τ)
    (hQ1 : Qp ≤ 1) (h_zero : ∀ j ∉ S, s j = 0) (h_noise : ∀ i, |ξ i| ≤ τ)
    (h_signal : ∀ i ∈ S, percentileTailMask (s + ξ) (fun _ => ()) Qp i = 1)
    (h_room : Fintype.card ι ≤ S.card + k + ⌈Qp * (Fintype.card ι : ℝ)⌉₊) :
    ‖hadamard (percentileFilteredGradient (s + ξ) (fun _ => ()) Qp) (supportMask Sᶜ)‖ ≤
      τ * √k := by
  set π : ι → Unit := fun _ => ()
  set K := keptCoords (s + ξ) π Qp ()
  have h_univ : fiber π () = Finset.univ := fiber_const ()
  have h_mem (i : ι) : i ∈ K ↔ percentileTailMask (s + ξ) π Qp i = 1 := by
    change i ∈ (fiber π ()).filter _ ↔ (if _ then (1 : ℝ) else 0) = 1
    rw [Finset.mem_filter, h_univ]
    constructor
    · exact fun h => if_pos h.2
    · intro h
      by_contra h_out
      rw [if_neg fun h' => h_out ⟨Finset.mem_univ i, h'⟩] at h
      exact zero_ne_one h
  have h_sub : S ⊆ K := fun i hi => (h_mem i).mpr (h_signal i hi)
  have h_card : (K \ S).card ≤ k := by
    have h_sparse := percentile_mask_sparsity (s + ξ) π hQ1 ()
    rw [h_univ, Finset.card_univ] at h_sparse
    have h_diff := Finset.card_sdiff_add_card_eq_card h_sub
    change K.card + _ ≤ _ at h_sparse
    omega
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖hadamard (percentileFilteredGradient (s + ξ) π Qp) (supportMask Sᶜ) i‖ ^ 2
      ≤ ∑ i, if i ∈ K \ S then τ ^ 2 else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        change |(s i + ξ i) * percentileTailMask (s + ξ) π Qp i *
          (if i ∈ Sᶜ then 1 else 0)| ^ 2 ≤ _
        by_cases hi : i ∈ S
        · rw [if_neg (fun h => Finset.mem_compl.mp h hi), mul_zero, abs_zero,
            if_neg (fun h => (Finset.mem_sdiff.mp h).2 hi), zero_pow two_ne_zero]
        · rw [if_pos (Finset.mem_compl.mpr hi), mul_one, h_zero i hi, zero_add]
          by_cases hk : i ∈ K
          · rw [(h_mem i).mp hk, mul_one, if_pos (Finset.mem_sdiff.mpr ⟨hk, hi⟩)]
            exact pow_le_pow_left₀ (abs_nonneg _) (h_noise i) 2
          · have h_mask : percentileTailMask (s + ξ) π Qp i = 0 :=
              (percentileTailMask_isZeroOne (s + ξ) π Qp i).resolve_right
                fun h => hk ((h_mem i).mpr h)
            rw [h_mask, mul_zero, abs_zero, zero_pow two_ne_zero]
            split_ifs <;> positivity
    _ = ((K \ S).card : ℝ) * τ ^ 2 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ τ ^ 2 * k := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h_card) (sq_nonneg τ)

omit [DecidableEq ι] in
/-- **Too Mild a Filter**: in a single layer under the signal gap, if the percentile keeps
at most `k` coordinates more than the signal needs, the ZSharp step gains at least
`ρ * 3 * ‖s‖² / (5 * ‖s‖ + 4 * τ * √k)`. At `k = 0` this is `3/5` of the best gain. -/
theorem mild_filter_gain_ge (s ξ : W ι) (ρ Qp : ℝ) (S : Finset ι) {τ : ℝ} (k : ℕ)
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hQ1 : Qp ≤ 1) (hs : s ≠ 0) (h_zero : ∀ j ∉ S, s j = 0)
    (h_noise : ∀ i, |ξ i| ≤ τ)
    (h_gap : ∀ i ∈ S, 4 * τ + 2 * |blockMean s (fun _ => ()) ()| < |s i|)
    (h_mild : S.card + ⌈Qp * (Fintype.card ι : ℝ)⌉₊ ≤ Fintype.card ι)
    (h_room : Fintype.card ι ≤ S.card + k + ⌈Qp * (Fintype.card ι : ℝ)⌉₊) :
    ρ * (3 * ‖s‖ ^ 2) / (5 * ‖s‖ + 4 * (τ * √k)) ≤
      inner ℝ s (zsharpAscent (s + ξ) (fun _ => ()) ρ Qp) := by
  classical
  have h_signal (i : ι) (hi : i ∈ S) :
      percentileTailMask (s + ξ) (fun _ => ()) Qp i = 1 := by
    refine mask_eq_one_of_mild _ _ Qp S
      (absDev_lt_of_signal_gap s ξ _ S h_zero h_noise h_gap) hi ?_
    rw [fiber_const, Finset.card_univ, Finset.filter_not, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
    omega
  have h_mask : hadamard s (percentileTailMask (s + ξ) (fun _ => ()) Qp) = s := by
    ext i
    change s i * percentileTailMask (s + ξ) (fun _ => ()) Qp i = s i
    by_cases hi : i ∈ S
    · rw [h_signal i hi, mul_one]
    · rw [h_zero i hi, zero_mul]
  have h_ratio (i : ι) (hi : i ∈ S) : 4 * |ξ i| ≤ |s i| := by
    have h_abs := abs_nonneg (blockMean s (fun _ => ()) ())
    linarith [h_noise i, h_gap i hi]
  have h_gain := masked_gain_ge s ξ (fun _ => ()) ρ Qp S hρ h_zero h_ratio
    (by rw [h_mask]; exact norm_pos_iff.mpr hs)
    (kept_noise_le s ξ Qp S k hτ hQ1 h_zero h_noise h_signal h_room)
  rwa [h_mask] at h_gain

/-- **Too Harsh a Filter**: if the percentile discards at least the coordinates without
signal, the noise is gone and the ZSharp step gains at least `3/5 * ρ` times the norm of
the signal that survives. -/
theorem harsh_filter_gain_ge (s ξ : W ι) (π : ι → Λ) (ρ Qp : ℝ) (S : Finset ι) {τ : ℝ}
    (hρ : 0 ≤ ρ) (h_zero : ∀ j ∉ S, s j = 0) (h_noise : ∀ i, |ξ i| ≤ τ)
    (h_gap : ∀ i ∈ S, 4 * τ + 2 * |blockMean s π (π i)| < |s i|)
    (h_harsh : ∀ i, ((fiber π (π i)).filter (· ∉ S)).card ≤
      ⌈Qp * ((fiber π (π i)).card : ℝ)⌉₊)
    (h_kept : 0 < ‖hadamard s (percentileTailMask (s + ξ) π Qp)‖) :
    3 / 5 * (ρ * ‖hadamard s (percentileTailMask (s + ξ) π Qp)‖) ≤
      inner ℝ s (zsharpAscent (s + ξ) π ρ Qp) := by
  have h_removed : hadamard (percentileFilteredGradient (s + ξ) π Qp) (supportMask Sᶜ) =
      0 := by
    ext i
    change (s + ξ) i * percentileTailMask (s + ξ) π Qp i * (if i ∈ Sᶜ then 1 else 0) = 0
    by_cases hi : i ∈ S
    · rw [if_neg (fun h => Finset.mem_compl.mp h hi), mul_zero]
    · rw [mask_eq_zero_of_harsh _ π Qp S
        (absDev_lt_of_signal_gap s ξ π S h_zero h_noise h_gap) hi (h_harsh i),
        mul_zero, zero_mul]
  have h_gain := masked_gain_ge s ξ π ρ Qp S (ν := 0) hρ h_zero
    (fun i hi => by linarith [h_noise i, h_gap i hi, abs_nonneg (blockMean s π (π i))])
    h_kept (by rw [h_removed, norm_zero])
  refine (le_of_eq ?_).trans h_gain
  rw [mul_zero, add_zero]
  field_simp

end LeanSharp
