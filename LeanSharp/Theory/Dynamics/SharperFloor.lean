/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.Dynamics.AlignmentObstruction
import LeanSharp.Theory.Dynamics.VanishingRadius
import LeanSharp.Theory.ImplicitRegularizer
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A Fourth-Order Floor for Smooth Hessians

`zsharp_convergence` bounds the squared distance to the optimum by a floor of order
$\rho^2$. This module improves that to order $\rho^4 + \eta\rho^2$ when the Hessian is
Lipschitz. The reason is that the first-order effect of the ascent step on the distance is
$\langle \varepsilon, \nabla L(w)\rangle$, which is nonnegative for every `0`/`1` mask, so it
pushes towards the optimum. Only curvature changes push away.

On a quadratic the Hessian is constant and the $\rho^4$ term is zero. There ZSharp converges
to the optimum at a fixed radius if the learning rate tends to zero, whereas
`exists_zsharp_two_cycle` shows that it need not at a constant one.

## Main definitions

* `HasTaylorHessian`: the gradient is linear up to `M * ‖b - a‖ ^ 2` with symmetric slope.
* `sharperFloor`: the floor $4M^2\rho^4/\mu^2 + 4\eta K^2\rho^2/\mu$.

## Main theorems

* `hasTaylorHessian_of_lipschitz`: a Lipschitz Hessian provides the Taylor bound.
* `inner_perturbed_gradient_ge`: the ascent step costs only $M^2\rho^4/\mu$ of descent.
* `zsharp_step_sharper`: the one-step contraction to `sharperFloor`.
* `zsharp_sharper_convergence`: geometric convergence to `sharperFloor`.
* `zsharp_tendsto_quadratic`: exact convergence at a fixed radius when the Hessian is
  constant and the learning rates tend to zero with divergent sum.
-/

namespace LeanSharp

open Filter Topology

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- `Hess` is a symmetric linearization of the gradient of `L` with error at most
`M * ‖b - a‖ ^ 2`. -/
def HasTaylorHessian (L : W ι → ℝ) (Hess : W ι → W ι →L[ℝ] W ι) (M : ℝ) : Prop :=
  0 ≤ M ∧ (∀ a, (Hess a).toLinearMap.IsSymmetric) ∧
    ∀ a b, ‖gradient L b - gradient L a - Hess a (b - a)‖ ≤ M * ‖b - a‖ ^ 2

/-- **Taylor Bound From a Lipschitz Hessian**. -/
theorem hasTaylorHessian_of_lipschitz (L : TwiceDifferentiable ι) {M : NNReal}
    (h_lip : LipschitzWith M (hessian L.toFun)) :
    HasTaylorHessian L.toFun (hessian L.toFun) M := by
  refine ⟨M.coe_nonneg, hessian_symmetric L, fun a b => ?_⟩
  have h_bound := (convex_closedBall a ‖b - a‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := gradient L.toFun) (f' := hessian L.toFun) (φ := hessian L.toFun a)
    (C := M * ‖b - a‖) (x := a) (y := b)
    (fun x _ => (differentiable_gradient L x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => (h_lip.norm_sub_le x a).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) M.coe_nonneg))
    (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.mpr le_rfl)
  rwa [mul_assoc, ← sq] at h_bound

/-- The ascent step never points against the gradient that drives it. -/
private lemma inner_zsharpPerturbation_nonneg (L : W ι → ℝ) (w : W ι) (π : ι → Λ) (ρ Qp : ℝ)
    (hρ : 0 ≤ ρ) : 0 ≤ inner ℝ (gradient L w) (zsharpPerturbation L w π ρ Qp) := by
  rcases hρ.eq_or_lt with h | h
  · have h_norm := norm_zsharpPerturbation_le L w π ρ Qp hρ
    rw [← h] at h_norm ⊢
    rw [norm_le_zero_iff.mp h_norm, inner_zero_right]
  · by_cases h_grad : gradient L w = 0
    · rw [h_grad, inner_zero_left]
    · exact (zsharpPerturbation_spec L w π ρ Qp h h_grad).2

/-- **Descent at the Perturbed Point**: for `M * ρ ≤ μ / 4` the gradient at the perturbed
point still points away from the optimum, up to `M ^ 2 * ρ ^ 4 / μ`. -/
theorem inner_perturbed_gradient_ge (L : StronglyConvexObjective ι) (w w_star : W ι)
    (π : ι → Λ) (ρ Qp : ℝ) {Hess : W ι → W ι →L[ℝ] W ι} {M : ℝ}
    (h_hess : HasTaylorHessian L.toFun Hess M) (h_crit : gradient L.toFun w_star = 0)
    (hρ : 0 ≤ ρ) (h_small : M * ρ ≤ L.μ / 4) :
    L.μ / 2 * ‖w - w_star‖ ^ 2 - M ^ 2 * ρ ^ 4 / L.μ ≤
      inner ℝ (gradient L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp)) (w - w_star) := by
  obtain ⟨hM, h_sym, h_taylor⟩ := h_hess
  have hμ : 0 < L.μ := L.strongly_convex.1
  set ε := zsharpPerturbation L.toFun w π ρ Qp
  set g := gradient L.toFun w with hg
  set d := ‖w - w_star‖
  have hε : ‖ε‖ ≤ ρ := norm_zsharpPerturbation_le L.toFun w π ρ Qp hρ
  -- The change of the gradient along the ascent step.
  set r₁ := gradient L.toFun (w + ε) - g - Hess w ε with hr₁
  have h_r₁ : ‖r₁‖ ≤ M * ρ ^ 2 := by
    have h := h_taylor w (w + ε)
    rw [add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hε 2) hM)
  -- The gradient itself, linearized at `w` and evaluated at the optimum.
  set r₂ := Hess w (w - w_star) - g with hr₂
  have h_r₂ : ‖r₂‖ ≤ M * d ^ 2 := by
    have h := h_taylor w w_star
    rw [h_crit, ← neg_sub w w_star, map_neg, norm_neg, sub_neg_eq_add, zero_sub,
      neg_add_eq_sub] at h
    exact h
  have h_mono : L.μ * d ^ 2 ≤ inner ℝ g (w - w_star) := by
    have h := gradient_strongly_monotone L.strongly_convex w_star w
    rwa [h_crit, sub_zero] at h
  have h_push : -(ρ * (M * d ^ 2)) ≤ inner ℝ (Hess w ε) (w - w_star) := by
    have h_swap : inner ℝ (Hess w ε) (w - w_star) = inner ℝ ε (Hess w (w - w_star)) :=
      h_sym w ε (w - w_star)
    have h_pos := inner_zsharpPerturbation_nonneg L.toFun w π ρ Qp hρ
    have h_cs := neg_le_of_abs_le (abs_real_inner_le_norm ε r₂)
    have h_mul := mul_le_mul hε h_r₂ (norm_nonneg _) hρ
    rw [h_swap, show Hess w (w - w_star) = g + r₂ by rw [hr₂]; abel, inner_add_right,
      real_inner_comm]
    linarith
  have h_rest : -(M * ρ ^ 2 * d) ≤ inner ℝ r₁ (w - w_star) := by
    have h_cs := neg_le_of_abs_le (abs_real_inner_le_norm r₁ (w - w_star))
    linarith [mul_le_mul_of_nonneg_right h_r₁ (norm_nonneg (w - w_star))]
  have h_young : M * ρ ^ 2 * d ≤ L.μ / 4 * d ^ 2 + M ^ 2 * ρ ^ 4 / L.μ := by
    have h_sq : 0 ≤ (L.μ * d - 2 * (M * ρ ^ 2)) ^ 2 / (4 * L.μ) := by positivity
    have h_eq : (L.μ * d - 2 * (M * ρ ^ 2)) ^ 2 / (4 * L.μ) =
        L.μ / 4 * d ^ 2 + M ^ 2 * ρ ^ 4 / L.μ - M * ρ ^ 2 * d := by
      field_simp
      ring
    linarith
  rw [show gradient L.toFun (w + ε) = g + Hess w ε + r₁ by rw [hr₁]; abel, inner_add_left,
    inner_add_left]
  linarith [mul_le_mul_of_nonneg_right h_small (sq_nonneg d)]

/-- The squared radius $4M^2\rho^4/\mu^2 + 4\eta K^2\rho^2/\mu$ that ZSharp reaches when the
Hessian is Lipschitz. -/
noncomputable def sharperFloor (K μ M η ρ : ℝ) : ℝ :=
  4 * M ^ 2 * ρ ^ 4 / μ ^ 2 + 4 * η * K ^ 2 * ρ ^ 2 / μ

/-- **Sharper One-Step Contraction**: for $\eta K^2 \le \mu/4$ and $M\rho \le \mu/4$ a step
contracts the squared distance by $1 - \eta\mu/2$ up to a multiple of `sharperFloor`. -/
theorem zsharp_step_sharper (L : StronglyConvexObjective ι) (w w_star : W ι) (η : ℕ → ℝ)
    (t : ℕ) (π : ι → Λ) (ρ Qp : ℝ) {Hess : W ι → W ι →L[ℝ] W ι} {M : ℝ}
    (h_hess : HasTaylorHessian L.toFun Hess M) (h_crit : gradient L.toFun w_star = 0)
    (hη : 0 ≤ η t) (hρ : 0 ≤ ρ) (h_tight : η t * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4)
    (h_small : M * ρ ≤ L.μ / 4) :
    ‖zsharpStep L.toFun w η t π ρ Qp - w_star‖ ^ 2 ≤
      (1 - η t * L.μ / 2) * ‖w - w_star‖ ^ 2 +
        η t * L.μ / 2 * sharperFloor L.smoothness L.μ M (η t) ρ := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have h_inner := inner_perturbed_gradient_ge L w w_star π ρ Qp h_hess h_crit hρ h_small
  set ε := zsharpPerturbation L.toFun w π ρ Qp with hε
  have h_norm : ‖gradient L.toFun (w + ε)‖ ^ 2 ≤
      (L.smoothness : ℝ) ^ 2 * (2 * ‖w - w_star‖ ^ 2 + 2 * ρ ^ 2) := by
    have h_lip := L.lipschitz.norm_sub_le (w + ε) w_star
    rw [h_crit, sub_zero, add_sub_right_comm] at h_lip
    have h_tri := (norm_add_le (w - w_star) ε).trans (add_le_add_right
      (norm_zsharpPerturbation_le L.toFun w π ρ Qp hρ) _)
    have h_pow := pow_le_pow_left₀ (norm_nonneg _)
      (h_lip.trans (mul_le_mul_of_nonneg_left h_tri L.smoothness.coe_nonneg)) 2
    rw [mul_pow] at h_pow
    refine h_pow.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    linarith [sq_nonneg (‖w - w_star‖ - ρ)]
  have h_floor : η t * L.μ / 2 * sharperFloor L.smoothness L.μ M (η t) ρ =
      2 * η t * (M ^ 2 * ρ ^ 4 / L.μ) + 2 * η t ^ 2 * (L.smoothness : ℝ) ^ 2 * ρ ^ 2 := by
    unfold sharperFloor
    field_simp
    ring
  rw [zsharpStep, ← hε, norm_descent_step_sq w w_star _ (η t), h_floor]
  have h1 := mul_le_mul_of_nonneg_left h_inner hη
  have h2 := mul_le_mul_of_nonneg_left h_norm (sq_nonneg (η t))
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_tight
    (sq_nonneg ‖w - w_star‖)) hη
  linarith

/-- **Convergence to the Sharper Floor**: at a constant learning rate the squared distance
decays geometrically to at most $4M^2\rho^4/\mu^2 + 4\eta K^2\rho^2/\mu$. -/
theorem zsharp_sharper_convergence (L : StronglyConvexObjective ι) (w0 w_star : W ι)
    {η ρ : ℝ} (π : ι → Λ) (Qp : ℝ) {Hess : W ι → W ι →L[ℝ] W ι} {M : ℝ}
    (h_hess : HasTaylorHessian L.toFun Hess M) (h_crit : gradient L.toFun w_star = 0)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (h_tight : η * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4)
    (h_rate : η * L.μ ≤ 2) (h_small : M * ρ ≤ L.μ / 4) (T : ℕ) :
    ‖zsharpSequence L.toFun w0 (fun _ => η) π ρ Qp T - w_star‖ ^ 2 ≤
      (1 - η * L.μ / 2) ^ T * ‖w0 - w_star‖ ^ 2 +
        sharperFloor L.smoothness L.μ M η ρ := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  induction T with
  | zero =>
    rw [pow_zero, one_mul, zsharpSequence]
    exact le_add_of_nonneg_right (by unfold sharperFloor; positivity)
  | succ T ih =>
    have h_step := zsharp_step_sharper L (zsharpSequence L.toFun w0 (fun _ => η) π ρ Qp T)
      w_star (fun _ => η) T π ρ Qp h_hess h_crit hη hρ h_tight h_small
    have h_mul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - η * L.μ / 2)
    beta_reduce at h_step
    rw [zsharpSequence, pow_succ (1 - η * L.μ / 2) T]
    linarith

/-- **Exact Convergence on Quadratics at a Fixed Radius**: if the gradient is exactly
linear, ZSharp with a fixed radius converges to the optimum whenever the learning rates
tend to zero and have divergent sum. -/
theorem zsharp_tendsto_quadratic (L : StronglyConvexObjective ι) (w0 w_star : W ι)
    (η : ℕ → ℝ) (π : ι → Λ) (ρ Qp : ℝ) {Hess : W ι → W ι →L[ℝ] W ι}
    (h_hess : HasTaylorHessian L.toFun Hess 0) (h_crit : gradient L.toFun w_star = 0)
    (hη : ∀ t, 0 ≤ η t) (hρ : 0 ≤ ρ)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4) (h_rate : ∀ t, η t * L.μ ≤ 2)
    (h_sum : Tendsto (fun T => ∑ t ∈ Finset.range T, η t) atTop atTop)
    (h_lim : Tendsto η atTop (𝓝 0)) :
    Tendsto (zsharpSequence L.toFun w0 η π ρ Qp) atTop (𝓝 w_star) := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have h_floor : Tendsto (fun t => sharperFloor L.smoothness L.μ 0 (η t) ρ) atTop (𝓝 0) := by
    have h_mul := h_lim.mul_const (4 * (L.smoothness : ℝ) ^ 2 * ρ ^ 2 / L.μ)
    rw [zero_mul] at h_mul
    refine h_mul.congr fun t => ?_
    unfold sharperFloor
    ring
  have h_sq : Tendsto (fun t => ‖zsharpSequence L.toFun w0 η π ρ Qp t - w_star‖ ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_perturbed_contraction (a := fun t => η t * L.μ / 2)
      (fun t => sq_nonneg _) (fun t => by have := hη t; positivity)
      (fun t => by linarith [h_rate t]) (fun t => ?_) ?_ h_floor
    · exact zsharp_step_sharper L _ w_star η t π ρ Qp h_hess h_crit (hη t) hρ (h_tight t)
        (by rw [zero_mul]; positivity)
    · refine (h_sum.atTop_mul_const (half_pos hμ)).congr fun T => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h_root := (Real.continuous_sqrt.tendsto 0).comp h_sq
  rw [Real.sqrt_zero] at h_root
  exact h_root.congr fun t => Real.sqrt_sq (norm_nonneg _)

end LeanSharp
