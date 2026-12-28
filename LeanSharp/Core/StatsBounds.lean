/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Stats
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt

/-!
# Statistical Norm Bounds

This module relates the empirical mean and variance of a vector to its norm. The two add
up to the mean squared coordinate, so both the mean and the standard deviation are at most
$\|g\|/\sqrt{n}$. These are the finite-dimensional handles used by the infinite-width
theorems in `Theory/InfiniteLimit`.

## Main Theorems

* `vectorMean_sq_add_vectorVariance`: $\mathrm{mean}(g)^2 + \mathrm{var}(g) = \|g\|^2/n$.
* `abs_vectorMean_le_norm_div_sqrt`: $|\mathrm{mean}(g)| \le \|g\|/\sqrt{n}$.
* `vectorStd_le_norm_div_sqrt`: $\mathrm{std}(g) \le \|g\|/\sqrt{n}$.
* `abs_vectorMean_le_norm`: $|\mathrm{mean}(g)| \le \|g\|$.
* `vectorStd_le_norm`: $\mathrm{std}(g) \le \|g\|$.
-/

namespace LeanSharp

open BigOperators

variable {ι : Type*} [Fintype ι]

/-- **Second-Moment Identity**: the squared mean and the variance add up to the mean
squared coordinate. -/
theorem vectorMean_sq_add_vectorVariance (g : W ι) :
    vectorMean g ^ 2 + vectorVariance g = ‖g‖ ^ 2 / (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vectorVariance, vectorMean, WithLp.equiv_apply, Real.norm_eq_abs, sq_abs]
  by_cases hn : (Fintype.card ι : ℝ) = 0
  · simp only [hn, div_zero, zero_pow two_ne_zero, add_zero]
  set m := (∑ i, g i) / (Fintype.card ι : ℝ) with hm
  have h_sum : ∑ i, g i = (Fintype.card ι : ℝ) * m := by
    rw [hm]
    field_simp
  have h_dev : ∑ i, (g i - m) ^ 2 = ∑ i, g i ^ 2 - (Fintype.card ι : ℝ) * m ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, h_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h_dev]
  field_simp
  ring

/-- `‖g‖ / √n` is the square root of the mean squared coordinate. -/
private lemma norm_div_sqrt_eq (g : W ι) :
    ‖g‖ / √(Fintype.card ι : ℝ) = √(‖g‖ ^ 2 / (Fintype.card ι : ℝ)) := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Mean Bound**: $|\mathrm{mean}(g)| \le \|g\|/\sqrt{n}$. -/
theorem abs_vectorMean_le_norm_div_sqrt (g : W ι) :
    |vectorMean g| ≤ ‖g‖ / √(Fintype.card ι : ℝ) := by
  rw [norm_div_sqrt_eq]
  refine Real.abs_le_sqrt ?_
  linarith [vectorMean_sq_add_vectorVariance g, vectorVariance_nonneg g]

/-- **Standard Deviation Bound**: $\mathrm{std}(g) \le \|g\|/\sqrt{n}$. -/
theorem vectorStd_le_norm_div_sqrt (g : W ι) :
    vectorStd g ≤ ‖g‖ / √(Fintype.card ι : ℝ) := by
  rw [norm_div_sqrt_eq]
  refine Real.sqrt_le_sqrt ?_
  linarith [vectorMean_sq_add_vectorVariance g, sq_nonneg (vectorMean g)]

/-- Dividing by the root of the dimension does not increase the norm. -/
private lemma norm_div_sqrt_le (g : W ι) : ‖g‖ / √(Fintype.card ι : ℝ) ≤ ‖g‖ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · rw [h, Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact norm_nonneg g
  · exact div_le_self (norm_nonneg g) (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr h))

/-- **Mean is bounded by the norm**: $|\mathrm{mean}(g)| \le \|g\|$. -/
lemma abs_vectorMean_le_norm (g : W ι) : |vectorMean g| ≤ ‖g‖ :=
  (abs_vectorMean_le_norm_div_sqrt g).trans (norm_div_sqrt_le g)

/-- **Standard deviation is bounded by the norm**: $\mathrm{std}(g) \le \|g\|$. -/
lemma vectorStd_le_norm (g : W ι) : vectorStd g ≤ ‖g‖ :=
  (vectorStd_le_norm_div_sqrt g).trans (norm_div_sqrt_le g)

end LeanSharp
