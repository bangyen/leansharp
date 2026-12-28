/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.StatsBounds
import LeanSharp.Theory.Robustness.SensitivityBounds

/-!
# Preservation From a Margin

`preservation_prob_lower_bound` assumes that small noise cannot push a coordinate out of
the Z-score window. This module derives that from a margin on the true gradient: the mean
and the standard deviation move by at most the norm of the noise.

## Main definitions

* `centered`: a vector minus its mean.

## Main theorems

* `vectorStd_eq_norm_centered`: the standard deviation is a scaled norm.
* `vectorStd_add_le`: the standard deviation is subadditive.
* `preserved_of_margin`: a coordinate with margin `(2 + z) * r` survives noise below `r`.
* `preservation_prob_of_margin`: the resulting probability bound, with no hypothesis on the
  filter.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The vector `g` with its mean subtracted from every coordinate. -/
noncomputable def centered (g : W ι) : W ι := WithLp.toLp 2 fun i => g i - vectorMean g

/-- The mean is additive. -/
private lemma vectorMean_add' (a b : W ι) :
    vectorMean (a + b) = vectorMean a + vectorMean b := by
  change (∑ i, (a i + b i)) / (Fintype.card ι : ℝ) = _
  rw [Finset.sum_add_distrib, add_div]
  rfl

/-- **Standard Deviation as a Norm**: `std g = ‖centered g‖ / √n`. -/
theorem vectorStd_eq_norm_centered (g : W ι) :
    vectorStd g = ‖centered g‖ / √(Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_div (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- **Subadditivity**: the standard deviation satisfies the triangle inequality. -/
theorem vectorStd_add_le (a b : W ι) : vectorStd (a + b) ≤ vectorStd a + vectorStd b := by
  have h_centered : centered (a + b) = centered a + centered b := by
    ext i
    change a i + b i - vectorMean (a + b) = a i - vectorMean a + (b i - vectorMean b)
    rw [vectorMean_add']
    ring
  simp only [vectorStd_eq_norm_centered, h_centered, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

/-- **Margin Implies Preservation**: if coordinate `i` of `g` lies inside the Z-score
window by at least `(2 + z) * r`, it stays inside after adding noise of norm at most `r`. -/
theorem preserved_of_margin (g ξ : W ι) {z r : ℝ} (hz : 0 ≤ z) (i : ι)
    (h_margin : |g i - vectorMean g| + (2 + z) * r ≤ z * vectorStd g) (h_noise : ‖ξ‖ ≤ r) :
    |(g + ξ) i - vectorMean (g + ξ)| ≤ z * vectorStd (g + ξ) := by
  have h_coord : |ξ i| ≤ r := (PiLp.norm_apply_le ξ i).trans h_noise
  have h_mean : |vectorMean ξ| ≤ r := (abs_vectorMean_le_norm ξ).trans h_noise
  have h_std : vectorStd g ≤ vectorStd (g + ξ) + r := by
    have h_tri := vectorStd_add_le (g + ξ) (-ξ)
    rw [add_neg_cancel_right] at h_tri
    have h_neg := vectorStd_le_norm (-ξ)
    rw [norm_neg] at h_neg
    linarith
  have h_dev : |(g + ξ) i - vectorMean (g + ξ)| ≤ |g i - vectorMean g| + 2 * r := by
    change |g i + ξ i - vectorMean (g + ξ)| ≤ _
    rw [vectorMean_add', show g i + ξ i - (vectorMean g + vectorMean ξ) =
      g i - vectorMean g + (ξ i - vectorMean ξ) by ring]
    linarith [abs_add_le (g i - vectorMean g) (ξ i - vectorMean ξ),
      abs_sub (ξ i) (vectorMean ξ)]
  linarith [mul_le_mul_of_nonneg_left h_std hz]

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- **Preservation Probability From a Margin**: if coordinate `i` of the true gradient lies
inside the Z-score window by at least `(2 + z) * r` and every noise coordinate has second
moment at most `σsq`, the filter keeps it with probability at least `1 - n * σsq / r ^ 2`. -/
theorem preservation_prob_of_margin (m : SignalNoiseModel ι Ω) {z r σsq : ℝ} (hz : 0 ≤ z)
    (hr : 0 < r) (i : ι) (h_noise : NoiseVarianceBound m σsq)
    (h_int_sq : ∀ i, Integrable (fun ω => ((m.noise ω) i) ^ 2))
    (h_margin : |m.g_true i - vectorMean m.g_true| + (2 + z) * r ≤ z * vectorStd m.g_true) :
    1 - Fintype.card ι * σsq / r ^ 2 ≤ preservationProb m z i :=
  preservation_prob_lower_bound m z i σsq h_noise h_int_sq (r ^ 2) (pow_pos hr 2)
    fun ω hω => preserved_of_margin m.g_true (m.noise ω) hz i h_margin
      (lt_of_pow_lt_pow_left₀ 2 hr.le hω).le

end LeanSharp
