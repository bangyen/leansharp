/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Theory.FilterCost

/-!
# Filter Cost Tests

This module exists to run the comparison of the SAM and ZSharp ascent steps on a concrete
loss, with every hypothesis discharged. The loss is linear, so its gradient is the same
vector everywhere and the first-order gains are exact.

## Definitions

* `linearLoss`: the loss with constant gradient `g`.

## Theorems

* `gradient_linearLoss`: the gradient of `linearLoss g` is `g`.
* `outlier_filtered_norm`: at `Q_p = 7/10` a layer of four ones and one `1/10` keeps only
  the `1/10`.
* `sam_beats_zsharp_on_outlier`: on that layer SAM raises the loss at least
  `9/10 * ρ` more than ZSharp.
-/

namespace LeanSharp.Tests

variable {ι : Type*} [Fintype ι]

/-- The gradient of a linear loss is its coefficient vector. -/
theorem gradient_linearLoss (g w : W ι) : gradient (fun v => inner ℝ g v) w = g := by
  unfold gradient
  rw [show (fun v : W ι => (inner ℝ g v : ℝ)) = innerSL ℝ g from rfl,
    ContinuousLinearMap.fderiv]
  exact (InnerProductSpace.toDual ℝ (W ι)).symm_apply_apply g

/-- The linear loss with constant gradient `g`, which is smooth with constant zero. -/
noncomputable def linearLoss (g : W ι) : SmoothObjective ι where
  toFun v := inner ℝ g v
  smoothness := 0
  differentiable := (innerSL ℝ g).differentiable
  lipschitz := by
    rw [show gradient (fun v => inner ℝ g v) = fun _ => g from
      funext (gradient_linearLoss g)]
    exact LipschitzWith.const g

/-- The filter keeps only the smallest coordinate of `(1/10, 1, 1, 1, 1)`. -/
theorem outlier_filtered_norm :
    ‖percentileFilteredGradient (outlierGradient 4 (1 / 10)) (fun _ => ()) (7 / 10)‖ =
      1 / 10 := by
  rw [filtered_outlierGradient (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    EuclideanSpace.norm_single, Real.norm_of_nonneg (by norm_num)]

/-- **Fully Instantiated Comparison**: at every point and radius, the SAM step raises the
linear loss by at least `9/10 * ρ` more than the ZSharp step. -/
theorem sam_beats_zsharp_on_outlier (w : W (Fin 5)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let L := (linearLoss (outlierGradient 4 (1 / 10))).toFun
    L (w + zsharpPerturbation L w (fun _ => ()) ρ (7 / 10)) + 9 / 10 * ρ ≤
      L (w + samPerturbation L w ρ) := by
  intro L
  have h_grad : gradient L w = outlierGradient 4 (1 / 10) := gradient_linearLoss _ w
  have h_gain := sam_gain_sub_zsharp_gain_ge (linearLoss (outlierGradient 4 (1 / 10))) w
    (fun _ => ()) ρ (7 / 10) hρ (by
      change ‖percentileFilteredGradient (gradient L w) _ _‖ ≠ 0
      rw [h_grad, outlier_filtered_norm]
      norm_num)
  change ρ * (‖gradient L w‖ - ‖percentileFilteredGradient (gradient L w) _ _‖) -
    ((0 : NNReal) : ℝ) * ρ ^ 2 ≤ L _ - L _ at h_gain
  rw [h_grad, outlier_filtered_norm, NNReal.coe_zero, zero_mul, sub_zero] at h_gain
  have h_one : 1 ≤ ‖outlierGradient 4 (1 / 10)‖ := by
    have h_coord := PiLp.norm_apply_le (outlierGradient 4 (1 / 10)) (Fin.succ 0)
    rwa [show outlierGradient 4 (1 / 10) (Fin.succ 0) = 1 from rfl, norm_one] at h_coord
  linarith [mul_le_mul_of_nonneg_left h_one hρ]

end LeanSharp.Tests
