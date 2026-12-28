/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.FilterCost.Ascent
import LeanSharp.Theory.SparseSignal.Recovery

/-!
# Ascent Along a Sparse True Gradient

This module compares the first-order gain of the two ascent steps on the *true* loss when
both are computed from the same noisy minibatch gradient. If the filter keeps exactly the
support of the true gradient, it removes only noise and ZSharp gains at least as much as
SAM. This is the counterpart of `inner_zsharpAscent_le`, where the gradient driving the
step is the true one and filtering can only cost.

## Main definitions

* `samAscent`: the SAM ascent step as a function of the gradient vector.

## Main theorems

* `samPerturbation_eq_samAscent`: the SAM perturbation is `samAscent` at the true gradient.
* `inner_supportMask_of_sparse`: masking to the support keeps the inner product with `s`.
* `samAscent_gain_le_zsharpAscent_gain`: ZSharp gains at least as much as SAM.
* `samAscent_gain_lt_zsharpAscent_gain`: strictly more if any noise is removed.
* `sparse_signal_bounds`: the gain and the kept norm in terms of the signal.
* `zsharpAscent_gain_ge`: ZSharp gains at least `3/5` of the noiseless optimum.
* `samAscent_gain_le`: SAM's gain shrinks with the noise outside the support.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- The SAM ascent step computed from an arbitrary gradient vector. -/
noncomputable def samAscent (g : W ι) (ρ : ℝ) : W ι :=
  if ‖g‖ = 0 then 0 else (ρ / ‖g‖) • g

/-- The SAM perturbation is the SAM ascent step at the true gradient. -/
theorem samPerturbation_eq_samAscent (L : W ι → ℝ) (w : W ι) (ρ : ℝ) :
    samPerturbation L w ρ = samAscent (gradient L w) ρ := rfl

variable [DecidableEq ι]

/-- A vector supported on `S` does not see what the mask of `S` removes. -/
theorem inner_supportMask_of_sparse (s g : W ι) (S : Finset ι) (h_zero : ∀ j ∉ S, s j = 0) :
    inner ℝ s (hadamard g (supportMask S)) = inner ℝ s g := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change g i * (if i ∈ S then 1 else 0) * s i = g i * s i
  by_cases hi : i ∈ S
  · rw [if_pos hi, mul_one]
  · rw [h_zero i hi, mul_zero, mul_zero]

/-- **Filtering Helps on a Sparse Gradient**: if the filter keeps exactly the support of
the true gradient `s` and the minibatch gradient `g` does not point against `s`, the
ZSharp step gains at least as much along `s` as the SAM step. -/
theorem samAscent_gain_le_zsharpAscent_gain (s g : W ι) (π : ι → Λ) (ρ Qp : ℝ)
    (S : Finset ι) (hρ : 0 ≤ ρ) (h_zero : ∀ j ∉ S, s j = 0) (h_dir : 0 ≤ inner ℝ s g)
    (h_filter : percentileFilteredGradient g π Qp = hadamard g (supportMask S)) :
    inner ℝ s (samAscent g ρ) ≤ inner ℝ s (zsharpAscent g π ρ Qp) := by
  by_cases h_ne : ‖percentileFilteredGradient g π Qp‖ = 0
  · simp only [zsharpAscent, if_pos h_ne, samAscent]
    exact le_rfl
  have h_pos : 0 < ‖percentileFilteredGradient g π Qp‖ :=
    (norm_nonneg _).lt_of_ne (Ne.symm h_ne)
  have h_le := norm_percentile_filtered_gradient_le g π Qp
  have h_g : ‖g‖ ≠ 0 := (h_pos.trans_le h_le).ne'
  simp only [zsharpAscent, if_neg h_ne, samAscent, if_neg h_g, inner_smul_right]
  conv_rhs => rw [h_filter, inner_supportMask_of_sparse s g S h_zero, ← h_filter]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hρ h_pos h_le) h_dir

/-- **Strict Improvement**: if in addition the filter removes something nonzero, `g`
points along `s` and the radius is positive, ZSharp gains strictly more. -/
theorem samAscent_gain_lt_zsharpAscent_gain (s g : W ι) (π : ι → Λ) (ρ Qp : ℝ)
    (S : Finset ι) (hρ : 0 < ρ) (h_zero : ∀ j ∉ S, s j = 0) (h_dir : 0 < inner ℝ s g)
    (h_filter : percentileFilteredGradient g π Qp = hadamard g (supportMask S))
    (h_strict : ‖percentileFilteredGradient g π Qp‖ < ‖g‖) :
    inner ℝ s (samAscent g ρ) < inner ℝ s (zsharpAscent g π ρ Qp) := by
  have h_inner := inner_supportMask_of_sparse s g S h_zero
  have h_ne : ‖percentileFilteredGradient g π Qp‖ ≠ 0 := by
    intro h
    rw [← h_filter, norm_eq_zero.mp h, inner_zero_right] at h_inner
    exact h_dir.ne h_inner
  have h_pos : 0 < ‖percentileFilteredGradient g π Qp‖ :=
    (norm_nonneg _).lt_of_ne (Ne.symm h_ne)
  simp only [zsharpAscent, if_neg h_ne, samAscent, if_neg (h_pos.trans h_strict).ne',
    inner_smul_right]
  conv_rhs => rw [h_filter, h_inner, ← h_filter]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hρ h_pos h_strict) h_dir

/-- **Signal Bounds**: if every signal entry is at least four times the noise, then `s + ξ`
gains between `3/4` and `5/4` of `‖s‖²` along `s`, and its restriction to the support has
norm at most `5/4 * ‖s‖`. -/
theorem sparse_signal_bounds (s ξ : W ι) (S : Finset ι) (h_zero : ∀ j ∉ S, s j = 0)
    (h_ratio : ∀ i ∈ S, 4 * |ξ i| ≤ |s i|) :
    3 / 4 * ‖s‖ ^ 2 ≤ inner ℝ s (s + ξ) ∧ inner ℝ s (s + ξ) ≤ 5 / 4 * ‖s‖ ^ 2 ∧
      ‖hadamard (s + ξ) (supportMask S)‖ ≤ 5 / 4 * ‖s‖ := by
  set ζ := hadamard ξ (supportMask S) with hζ
  have h_ζ : ‖ζ‖ ≤ 1 / 4 * ‖s‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change |ξ i * (if i ∈ S then 1 else 0)| ≤ 1 / 4 * |s i|
    by_cases hi : i ∈ S
    · rw [if_pos hi, mul_one]
      linarith [h_ratio i hi]
    · rw [if_neg hi, mul_zero, abs_zero]
      positivity
  have h_cs := abs_le.mp ((abs_real_inner_le_norm s ζ).trans
    (mul_le_mul_of_nonneg_left h_ζ (norm_nonneg s)))
  rw [hζ, inner_supportMask_of_sparse s ξ S h_zero] at h_cs
  have h_split : hadamard (s + ξ) (supportMask S) = s + ζ := by
    ext i
    change (s i + ξ i) * (if i ∈ S then 1 else 0) = s i + ξ i * (if i ∈ S then 1 else 0)
    by_cases hi : i ∈ S
    · rw [if_pos hi, mul_one, mul_one]
    · rw [if_neg hi, h_zero i hi, mul_zero, mul_zero, add_zero]
  rw [inner_add_right, real_inner_self_eq_norm_sq, h_split]
  refine ⟨by linarith [h_cs.1], by linarith [h_cs.2], ?_⟩
  linarith [norm_add_le s ζ]

/-- **ZSharp Keeps the Signal**: when the filter recovers the support, the ZSharp step
gains at least `3/5 * ρ * ‖s‖`, where `ρ * ‖s‖` is the best possible gain. The number of
noisy coordinates does not enter. -/
theorem zsharpAscent_gain_ge (s ξ : W ι) (π : ι → Λ) (ρ Qp : ℝ) (S : Finset ι) (hρ : 0 ≤ ρ)
    (h_zero : ∀ j ∉ S, s j = 0) (h_ratio : ∀ i ∈ S, 4 * |ξ i| ≤ |s i|)
    (h_filter : percentileFilteredGradient (s + ξ) π Qp =
      hadamard (s + ξ) (supportMask S)) :
    3 / 5 * (ρ * ‖s‖) ≤ inner ℝ s (zsharpAscent (s + ξ) π ρ Qp) := by
  obtain ⟨h_low, -, h_norm⟩ := sparse_signal_bounds s ξ S h_zero h_ratio
  rcases (norm_nonneg s).eq_or_lt with h_s | h_s
  · rw [norm_eq_zero.mp h_s.symm, inner_zero_left, norm_zero, mul_zero, mul_zero]
  have h_inner := inner_supportMask_of_sparse s (s + ξ) S h_zero
  have h_ne : ‖percentileFilteredGradient (s + ξ) π Qp‖ ≠ 0 := by
    intro h
    rw [← h_filter, norm_eq_zero.mp h, inner_zero_right] at h_inner
    nlinarith
  have h_pos : 0 < ‖percentileFilteredGradient (s + ξ) π Qp‖ :=
    (norm_nonneg _).lt_of_ne (Ne.symm h_ne)
  simp only [zsharpAscent, if_neg h_ne, inner_smul_right]
  conv_rhs => rw [h_filter, h_inner, ← h_filter]
  rw [div_mul_eq_mul_div ρ, le_div_iff₀ h_pos]
  rw [← h_filter] at h_norm
  calc 3 / 5 * (ρ * ‖s‖) * ‖percentileFilteredGradient (s + ξ) π Qp‖
      ≤ 3 / 5 * (ρ * ‖s‖) * (5 / 4 * ‖s‖) :=
        mul_le_mul_of_nonneg_left h_norm (by positivity)
    _ = ρ * (3 / 4 * ‖s‖ ^ 2) := by ring
    _ ≤ ρ * inner ℝ s (s + ξ) := mul_le_mul_of_nonneg_left h_low hρ

omit [DecidableEq ι] in
/-- **SAM Is Diluted by Noise**: the SAM step's gain along `s` is at most
`5/4 * ρ * ‖s‖²` divided by any lower bound `N` on the minibatch gradient's norm. -/
theorem samAscent_gain_le (s ξ : W ι) (ρ : ℝ) (S : Finset ι) (hρ : 0 ≤ ρ) {N : ℝ}
    (hN : 0 < N) (h_norm : N ≤ ‖s + ξ‖) (h_zero : ∀ j ∉ S, s j = 0)
    (h_ratio : ∀ i ∈ S, 4 * |ξ i| ≤ |s i|) :
    inner ℝ s (samAscent (s + ξ) ρ) ≤ 5 / 4 * (ρ * ‖s‖ ^ 2) / N := by
  classical
  obtain ⟨-, h_up, -⟩ := sparse_signal_bounds s ξ S h_zero h_ratio
  have h_pos := hN.trans_le h_norm
  rw [samAscent, if_neg h_pos.ne', inner_smul_right, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ hN h_norm
  linarith [mul_le_mul_of_nonneg_left h_up hρ]

end LeanSharp
