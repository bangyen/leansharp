/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Perturbation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# What ZSharp Implicitly Regularizes

SAM descends along the gradient at the perturbed point. To first order in `ρ` this is the
gradient of $L + \rho\|\nabla L\|$, the known gradient-norm penalty. This module proves the
analogue for ZSharp: wherever no two coordinates of a layer tie, its descent direction is
the gradient of $L + \rho\|(\nabla L)_\Omega\|$ to first order. The filter therefore changes the
penalty from the whole gradient norm to the norm of the kept coordinates.

The mask jumps where coordinates tie. The no-tie condition keeps it constant near `w`, so
the penalty is differentiable there.

## Main definitions

* `maskMap`: masking as a continuous linear map.

## Main theorems

* `differentiable_gradient`: the gradient of a $C^2$ loss is differentiable.
* `inner_hadamard_hadamard`: a `0`/`1` mask is self-adjoint and idempotent.
* `gradient_norm_masked`: the gradient of $\|m \odot \nabla L\|$ for a fixed mask.
* `percentileTailMask_eventually_eq`: without ties the percentile mask is locally constant.
* `hasDerivAt_masked_ascent`: the first-order effect of a masked ascent step.
* `hasDerivAt_zsharp_gradient`: ZSharp penalizes the filtered gradient norm.
* `hasDerivAt_sam_gradient`: SAM penalizes the full gradient norm.
-/

namespace LeanSharp

open Filter Topology

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- Masking by `m` as a continuous linear map. -/
noncomputable def maskMap (m : W ι) : W ι →L[ℝ] W ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => hadamard g m
      map_add' := fun a b => by
        ext i
        exact add_mul (a i) (b i) (m i)
      map_smul' := fun c a => by
        ext i
        exact mul_assoc c (a i) (m i) }

/-- The gradient map of a $C^2$ loss is differentiable. -/
theorem differentiable_gradient (L : TwiceDifferentiable ι) :
    Differentiable ℝ (gradient L.toFun) := by
  have h' : ContDiff ℝ (1 + 1) L.toFun := L.differentiable
  have h_fderiv : Differentiable ℝ (fderiv ℝ L.toFun) :=
    (contDiff_succ_iff_fderiv.mp h').2.2.differentiable (by decide)
  exact fun w => (((InnerProductSpace.toDual ℝ (W ι)).symm.hasFDerivAt).comp w
    (h_fderiv w).hasFDerivAt).differentiableAt

/-- **Mask Projection**: a `0`/`1` mask can be dropped from one side of an inner product. -/
theorem inner_hadamard_hadamard (a b m : W ι) (hm : IsZeroOneMask m) :
    inner ℝ (hadamard a m) (hadamard b m) = inner ℝ (hadamard a m) b := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change b i * m i * (a i * m i) = b i * (a i * m i)
  rcases hm i with h | h <;> change m i = _ at h <;> rw [h] <;> ring

/-- **Gradient of the Masked Norm**: for a fixed `0`/`1` mask `m`, the gradient of
$\|m \odot \nabla L\|$ is the Hessian applied to the normalized masked gradient. -/
theorem gradient_norm_masked (L : TwiceDifferentiable ι) (w m : W ι) (hm : IsZeroOneMask m)
    (h_ne : ‖hadamard (gradient L.toFun w) m‖ ≠ 0) :
    gradient (fun v => ‖hadamard (gradient L.toFun v) m‖) w =
      hessian L.toFun w ((1 / ‖hadamard (gradient L.toFun w) m‖) •
        hadamard (gradient L.toFun w) m) := by
  set N := ‖hadamard (gradient L.toFun w) m‖
  have h_inner : HasFDerivAt (fun v => maskMap m (gradient L.toFun v))
      ((maskMap m).comp (hessian L.toFun w)) w :=
    (maskMap m).hasFDerivAt.comp w (differentiable_gradient L w).hasFDerivAt
  have h_norm := (h_inner.norm_sq).sqrt (pow_ne_zero 2 h_ne)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h_norm
  change HasFDerivAt (fun v => ‖hadamard (gradient L.toFun v) m‖) _ w at h_norm
  apply (InnerProductSpace.toDual ℝ (W ι)).injective
  rw [show InnerProductSpace.toDual ℝ (W ι)
    (gradient (fun v => ‖hadamard (gradient L.toFun v) m‖) w) = _ from
      LinearIsometryEquiv.apply_symm_apply _ _, h_norm.fderiv]
  ext x
  rw [InnerProductSpace.toDual_apply_apply]
  have h_sym := hessian_symmetric L w (hadamard (gradient L.toFun w) m) x
  have h_mask := inner_hadamard_hadamard (gradient L.toFun w) (hessian L.toFun w x) m hm
  change (1 / (2 * N)) * (2 • inner ℝ (hadamard (gradient L.toFun w) m)
    (hadamard (hessian L.toFun w x) m)) = inner ℝ (hessian L.toFun w _) x
  change inner ℝ (hessian L.toFun w (hadamard (gradient L.toFun w) m)) x =
    inner ℝ (hadamard (gradient L.toFun w) m) (hessian L.toFun w x) at h_sym
  rw [h_mask, ← h_sym, map_smul, inner_smul_left]
  change _ = 1 / N * inner ℝ (hessian L.toFun w (hadamard (gradient L.toFun w) m)) x
  rw [two_nsmul]
  field_simp
  ring

/-- **Locally Constant Mask**: if no two coordinates of a layer have the same deviation at
`g₀`, the percentile mask does not change near `g₀`. -/
theorem percentileTailMask_eventually_eq (g₀ : W ι) (π : ι → Λ) (Qp : ℝ)
    (h_ties : ∀ i k, π k = π i → k ≠ i → absDev g₀ π k ≠ absDev g₀ π i) :
    ∀ᶠ g in 𝓝 g₀, percentileTailMask g π Qp = percentileTailMask g₀ π Qp := by
  have h_cont (i : ι) : Continuous fun g : W ι => absDev g π i := by
    change Continuous fun g : W ι =>
      |g i - (∑ k ∈ fiber π (π i), g k) / ((fiber π (π i)).card : ℝ)|
    fun_prop
  have h_order : ∀ᶠ g in 𝓝 g₀, ∀ i k, π k = π i →
      (absDev g π k < absDev g π i ↔ absDev g₀ π k < absDev g₀ π i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases h_layer : π k = π i
    · by_cases h_eq : k = i
      · subst h_eq
        exact Eventually.of_forall fun g _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
      · rcases lt_or_gt_of_ne (h_ties i k h_layer h_eq) with h | h
        · filter_upwards [(h_cont k).continuousAt.eventually_lt (h_cont i).continuousAt h]
            with g hg _
          exact iff_of_true hg h
        · filter_upwards [(h_cont i).continuousAt.eventually_lt (h_cont k).continuousAt h]
            with g hg _
          exact iff_of_false hg.not_gt h.not_gt
    · exact Eventually.of_forall fun g h => absurd h h_layer
  filter_upwards [h_order] with g hg
  have h_below (i : ι) : strictlyBelow g π i = strictlyBelow g₀ π i :=
    Finset.filter_congr fun k hk => hg i k (Finset.mem_filter.mp hk).2
  unfold percentileTailMask
  simp only [h_below]

/-- **Masked Ascent to First Order**: moving `ρ` along the normalized masked gradient
changes the gradient at the rate of the gradient of $\|m \odot \nabla L\|$. -/
theorem hasDerivAt_masked_ascent (L : TwiceDifferentiable ι) (w m : W ι)
    (hm : IsZeroOneMask m) (h_ne : ‖hadamard (gradient L.toFun w) m‖ ≠ 0) :
    HasDerivAt (fun ρ : ℝ => gradient L.toFun (w +
        (ρ / ‖hadamard (gradient L.toFun w) m‖) • hadamard (gradient L.toFun w) m))
      (gradient (fun v => ‖hadamard (gradient L.toFun v) m‖) w) 0 := by
  rw [gradient_norm_masked L w m hm h_ne]
  set u := (1 / ‖hadamard (gradient L.toFun w) m‖) • hadamard (gradient L.toFun w) m with hu
  have h_line : HasDerivAt (fun ρ : ℝ => w + ρ • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
  have h_grad : HasFDerivAt (gradient L.toFun) (hessian L.toFun w) (w + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (differentiable_gradient L w).hasFDerivAt
  refine (h_grad.comp_hasDerivAt 0 h_line).congr_of_eventuallyEq
    (Eventually.of_forall fun ρ => ?_)
  change gradient L.toFun (w + _) = gradient L.toFun (w + ρ • u)
  rw [hu, smul_smul, mul_one_div]

/-- **ZSharp's Implicit Penalty**: at a point where no two coordinates of a layer tie and
the filter keeps something nonzero, the ZSharp descent direction changes with `ρ` at the
rate of the gradient of $\|(\nabla L)_\Omega\|$. To first order ZSharp descends
$L + \rho\|(\nabla L)_\Omega\|$. -/
theorem hasDerivAt_zsharp_gradient (L : TwiceDifferentiable ι) (w : W ι) (π : ι → Λ)
    (Qp : ℝ) (h_ties : ∀ i k, π k = π i → k ≠ i →
      absDev (gradient L.toFun w) π k ≠ absDev (gradient L.toFun w) π i)
    (h_ne : ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖ ≠ 0) :
    HasDerivAt (fun ρ : ℝ => gradient L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp))
      (gradient (fun v => ‖percentileFilteredGradient (gradient L.toFun v) π Qp‖) w) 0 := by
  have h_local : (fun v => ‖percentileFilteredGradient (gradient L.toFun v) π Qp‖) =ᶠ[𝓝 w]
      fun v => ‖hadamard (gradient L.toFun v)
        (percentileTailMask (gradient L.toFun w) π Qp)‖ := by
    filter_upwards [(differentiable_gradient L w).continuousAt.eventually
      (percentileTailMask_eventually_eq _ π Qp h_ties)] with v hv
    rw [percentileFilteredGradient, hv]
  have h_masked := hasDerivAt_masked_ascent L w
    (percentileTailMask (gradient L.toFun w) π Qp) (percentileTailMask_isZeroOne _ π Qp) h_ne
  rw [show gradient (fun v => ‖percentileFilteredGradient (gradient L.toFun v) π Qp‖) w = _
    from congrArg (InnerProductSpace.toDual ℝ (W ι)).symm h_local.fderiv_eq]
  refine h_masked.congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_)
  simp only [zsharpPerturbation, if_neg h_ne]
  rfl

/-- **SAM's Implicit Penalty**: where the gradient is nonzero, the SAM descent direction
changes with `ρ` at the rate of the gradient of $\|\nabla L\|$. -/
theorem hasDerivAt_sam_gradient (L : TwiceDifferentiable ι) (w : W ι)
    (h_ne : ‖gradient L.toFun w‖ ≠ 0) :
    HasDerivAt (fun ρ : ℝ => gradient L.toFun (w + samPerturbation L.toFun w ρ))
      (gradient (fun v => ‖gradient L.toFun v‖) w) 0 := by
  have h_one (g : W ι) : hadamard g (WithLp.toLp 2 fun _ => 1) = g := by
    ext i
    exact mul_one (g i)
  have h_masked := hasDerivAt_masked_ascent L w (WithLp.toLp 2 fun _ => 1)
    (fun _ => Or.inr rfl) (by rwa [h_one])
  simp only [h_one] at h_masked
  refine h_masked.congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_)
  simp only [samPerturbation, if_neg h_ne]

end LeanSharp
