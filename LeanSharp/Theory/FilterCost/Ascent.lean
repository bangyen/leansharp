/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Perturbation
import LeanSharp.Core.Taylor.SmoothDescent

/-!
# The First-Order Cost of Filtering

This module compares how far the ZSharp and SAM ascent steps raise the loss. To first
order SAM gains $\rho\|g\|$ and ZSharp gains $\rho\|g_\Omega\|$, where $g_\Omega$ is the
filtered gradient, so filtering never gives a stronger first-order ascent.

## Main theorems

* `inner_hadamard_self_eq_norm_sq`: a masked vector meets the original in its own energy.
* `inner_zsharpAscent`: the first-order gain is $\rho\|g_\Omega\|$.
* `inner_zsharpAscent_le`: that gain is at most SAM's $\rho\|g\|$.
* `smooth_ascent_lower`: the lower half of the quadratic bound for smooth losses.
* `abs_zsharp_gain_sub_le`: the actual gain is $\rho\|g_\Omega\|$ up to $K\rho^2/2$.
* `sam_gain_sub_zsharp_gain_ge`: SAM raises the loss by at least
  $\rho(\|g\| - \|g_\Omega\|) - K\rho^2$ more than ZSharp.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- **Masked Energy**: the inner product of a vector with its masked copy is the squared
norm of the copy. -/
theorem inner_hadamard_self_eq_norm_sq (g m : W ι) (hm : IsZeroOneMask m) :
    inner ℝ g (hadamard g m) = ‖hadamard g m‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  change g i * m i * g i = (g i * m i) ^ 2
  rcases hm i with h | h <;> change m i = _ at h <;> rw [h] <;> ring

/-- **First-Order Gain**: if the filter keeps something nonzero, the ascent step gains
`ρ * ‖g_Ω‖` along the gradient. -/
theorem inner_zsharpAscent (g : W ι) (π : ι → Λ) (ρ Qp : ℝ)
    (h_ne : ‖percentileFilteredGradient g π Qp‖ ≠ 0) :
    inner ℝ g (zsharpAscent g π ρ Qp) = ρ * ‖percentileFilteredGradient g π Qp‖ := by
  simp only [zsharpAscent, if_neg h_ne]
  rw [inner_smul_right, percentileFilteredGradient,
    inner_hadamard_self_eq_norm_sq g _ (percentileTailMask_isZeroOne g π Qp)]
  rw [percentileFilteredGradient] at h_ne
  field_simp

/-- **Filtering Never Helps to First Order**: the gain along the gradient is at most the
`ρ * ‖g‖` of the SAM step. -/
theorem inner_zsharpAscent_le (g : W ι) (π : ι → Λ) (ρ Qp : ℝ) (hρ : 0 ≤ ρ) :
    inner ℝ g (zsharpAscent g π ρ Qp) ≤ ρ * ‖g‖ := by
  refine (real_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_zsharpAscent_le g π ρ Qp hρ) (norm_nonneg g)

/-- **Quadratic Lower Bound**: a smooth loss falls below its linearization by at most
$K\|\varepsilon\|^2/2$. This is `smooth_descent` for the negated loss. -/
theorem smooth_ascent_lower (L : SmoothObjective ι) (w ε : W ι) :
    L.toFun w + inner ℝ (gradient L.toFun w) ε - (L.smoothness : ℝ) / 2 * ‖ε‖ ^ 2 ≤
      L.toFun (w + ε) := by
  have h_grad : gradient (fun v => -L.toFun v) = fun v => -gradient L.toFun v := by
    funext v
    unfold gradient
    rw [fderiv_fun_neg, map_neg]
  have h_neg := smooth_descent
    ⟨fun v => -L.toFun v, L.smoothness, L.differentiable.neg, h_grad ▸ L.lipschitz.neg⟩ w ε
  simp only [h_grad, inner_neg_left] at h_neg
  linarith

/-- **Actual Gain**: when the filter keeps something nonzero, the ascent step raises a
smooth loss by $\rho\|g_\Omega\|$, up to $K\rho^2/2$. -/
theorem abs_zsharp_gain_sub_le (L : SmoothObjective ι) (w : W ι) (π : ι → Λ) (ρ Qp : ℝ)
    (hρ : 0 ≤ ρ) (h_ne : ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖ ≠ 0) :
    |L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp) - L.toFun w -
        ρ * ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖| ≤
      (L.smoothness : ℝ) / 2 * ρ ^ 2 := by
  have h_inner := inner_zsharpAscent (gradient L.toFun w) π ρ Qp h_ne
  rw [← zsharpPerturbation_eq_zsharpAscent] at h_inner
  have h_upper := smooth_descent L w (zsharpPerturbation L.toFun w π ρ Qp)
  have h_lower := smooth_ascent_lower L w (zsharpPerturbation L.toFun w π ρ Qp)
  have h_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_zsharpPerturbation_le L.toFun w π ρ Qp hρ) 2)
    (by positivity : 0 ≤ (L.smoothness : ℝ) / 2)
  rw [h_inner] at h_upper h_lower
  rw [abs_le]
  constructor <;> linarith

/-- **SAM Against ZSharp**: the SAM step raises a smooth loss by at least
$\rho(\|g\| - \|g_\Omega\|) - K\rho^2$ more than the ZSharp step. For a small enough radius
SAM is the stronger ascent wherever the filter removes any energy. -/
theorem sam_gain_sub_zsharp_gain_ge (L : SmoothObjective ι) (w : W ι) (π : ι → Λ)
    (ρ Qp : ℝ) (hρ : 0 ≤ ρ)
    (h_ne : ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖ ≠ 0) :
    ρ * (‖gradient L.toFun w‖ - ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖) -
        (L.smoothness : ℝ) * ρ ^ 2 ≤
      L.toFun (w + samPerturbation L.toFun w ρ) -
        L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp) := by
  have h_zsharp := (abs_le.mp (abs_zsharp_gain_sub_le L w π ρ Qp hρ h_ne)).2
  have h_grad : ‖gradient L.toFun w‖ ≠ 0 := fun h => h_ne (le_antisymm
    (h ▸ norm_percentile_filtered_gradient_le (gradient L.toFun w) π Qp) (norm_nonneg _))
  have h_inner : inner ℝ (gradient L.toFun w) (samPerturbation L.toFun w ρ) =
      ρ * ‖gradient L.toFun w‖ := by
    simp only [samPerturbation, if_neg h_grad]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h_sam := smooth_ascent_lower L w (samPerturbation L.toFun w ρ)
  have h_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_samPerturbation_le L.toFun w ρ hρ) 2)
    (by positivity : 0 ≤ (L.smoothness : ℝ) / 2)
  rw [h_inner] at h_sam
  linarith

end LeanSharp
