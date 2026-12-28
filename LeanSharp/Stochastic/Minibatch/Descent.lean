/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Integrability
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional Descent of Minibatch ZSharp

This module derives the one-step conditional descent bound for the paper's stochastic
update from conditional unbiasedness and bounded variance. No descent envelope or
alignment condition is assumed.

## Main definitions

* `minibatchPenalty`: the constant part of the one-step bound.

## Main theorems

* `condExp_inner_noise` (on `MinibatchOracle`): the noise is conditionally orthogonal to the
  gradient at the current iterate.
* `minibatch_conditional_descent`: the conditional descent bound.
* `minibatch_expected_descent`: its integrated form.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 : W ι} {η ρ : ℕ → ℝ}
variable {π : ι → Λ} {Qp σsq : ℝ} {w : ℕ → Ω → W ι}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Conditional Orthogonality**: the gradient at the current iterate is determined by the
past, so it pulls out of the conditional expectation and meets mean-zero noise. -/
theorem MinibatchOracle.condExp_inner_noise (h : MinibatchOracle L G w ℱ σsq) {t : ℕ}
    (hw : MemLp (w t) 2 ℙ) :
    ℙ[fun ω => inner ℝ (gradient L.toFun (w t ω)) (minibatchNoise L.toFun G w t ω) | ℱ t]
      =ᵐ[ℙ] 0 := by
  have h_pull := condExp_bilin_of_stronglyMeasurable_left (μ := ℙ) (m := ℱ t) (innerSL ℝ)
    (L.lipschitz.continuous.comp_stronglyMeasurable (h.adapted t))
    (integrable_inner_of_memLp (memLp_gradient_comp L hw) (h.noise_memLp t))
    ((h.noise_memLp t).integrable one_le_two)
  refine h_pull.trans ?_
  filter_upwards [h.noise_mean t] with ω hω
  rw [hω, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The constant part of the one-step bound: gradient noise and perturbation. -/
noncomputable def minibatchPenalty (K σsq η ρ : ℝ) : ℝ :=
  K * η ^ 2 * σsq + 3 / 2 * η * K ^ 2 * ρ ^ 2

/-- **Conditional Minibatch Descent**: for $0 \le \eta_t$ and $\eta_t K \le 1/2$,
$$E[L(w_{t+1}) \mid \mathcal F_t] \le L(w_t) - \tfrac{\eta_t}{4}\|\nabla L(w_t)\|^2
  + K\eta_t^2\sigma^2 + \tfrac32 \eta_t K^2\rho_t^2.$$ -/
theorem minibatch_conditional_descent
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2) (t : ℕ) :
    ℙ[fun ω => L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp (t + 1) ω) | ℱ t] ≤ᵐ[ℙ]
      fun ω => L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω) -
        (η t / 4) * ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2 +
        minibatchPenalty L.smoothness σsq (η t) (ρ t) := by
  have hw := h.memLp_iterate hρ
  set w := zsharpMinibatchSequence G w0 η ρ π Qp with hw_def
  set K : ℝ := (L.smoothness : ℝ)
  let A : Ω → ℝ := fun ω => L.toFun (w t ω) -
    (η t / 4) * ‖gradient L.toFun (w t ω)‖ ^ 2 + minibatchPenalty K σsq (η t) (ρ t) -
      K * η t ^ 2 * σsq
  let X : Ω → ℝ := fun ω =>
    inner ℝ (gradient L.toFun (w t ω)) (minibatchNoise L.toFun G w t ω)
  let S : Ω → ℝ := fun ω => ‖minibatchNoise L.toFun G w t ω‖ ^ 2
  have h_grad := memLp_gradient_comp L (hw t)
  have hA_int : Integrable A ℙ :=
    (((integrable_smooth_comp L (hw t)).sub (h_grad.norm.integrable_sq.const_mul _)).add
      (integrable_const _)).sub (integrable_const _)
  have hX_int : Integrable X ℙ := integrable_inner_of_memLp h_grad (h.noise_memLp t)
  have hS_int : Integrable S ℙ := (h.noise_memLp t).norm.integrable_sq
  have hA_meas : StronglyMeasurable[ℱ t] A :=
    (((L.differentiable.continuous.comp_stronglyMeasurable (h.adapted t)).sub
      (((L.lipschitz.continuous.comp_stronglyMeasurable (h.adapted t)).norm.pow 2).const_mul
        _)).add stronglyMeasurable_const).sub stronglyMeasurable_const
  have h_path : (fun ω => L.toFun (w (t + 1) ω)) ≤ᵐ[ℙ]
      A + ((2 * K * η t ^ 2 - η t) • X + (K * η t ^ 2) • S) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have h_step := minibatch_step_descent L (G t ω) (h.sample_lipschitz t ω) (w t ω)
      (η t) (ρ t) σsq π Qp (hη t) (hρ t) (h_tight t)
    refine h_step.trans (le_of_eq ?_)
    simp only [A, X, S, K, minibatchPenalty, minibatchNoise, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have h_mono := condExp_mono (m := ℱ t) (integrable_smooth_comp L (hw (t + 1)))
    (hA_int.add ((hX_int.smul _).add (hS_int.smul _))) h_path
  have h_outer := condExp_add hA_int
    ((hX_int.smul (2 * K * η t ^ 2 - η t)).add (hS_int.smul (K * η t ^ 2))) (ℱ t)
  have h_inner := condExp_add (hX_int.smul (2 * K * η t ^ 2 - η t))
    (hS_int.smul (K * η t ^ 2)) (ℱ t)
  have hA_cond : ℙ[A | ℱ t] = A := condExp_of_stronglyMeasurable (ℱ.le t) hA_meas hA_int
  have h_coeff : 0 ≤ K * η t ^ 2 := mul_nonneg L.smoothness.coe_nonneg (sq_nonneg _)
  filter_upwards [h_mono, h_outer, h_inner, condExp_smul (2 * K * η t ^ 2 - η t) X (ℱ t),
    condExp_smul (K * η t ^ 2) S (ℱ t), h.condExp_inner_noise (hw t), h.noise_variance t]
    with ω h1 h2 h3 h4 h5 h6 h7
  rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6,
    Pi.zero_apply, smul_zero, zero_add, hA_cond, smul_eq_mul] at h1
  have h_var := mul_le_mul_of_nonneg_left h7 h_coeff
  simp only [A] at h1
  linarith

/-- **Expected Minibatch Descent**: the conditional bound integrated over all noise. -/
theorem minibatch_expected_descent
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2) (t : ℕ) :
    𝔼[fun ω => L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp (t + 1) ω)] ≤
      𝔼[fun ω => L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)] -
        (η t / 4) *
          𝔼[fun ω => ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2] +
        minibatchPenalty L.smoothness σsq (η t) (ρ t) := by
  have hw := h.memLp_iterate hρ
  have h_loss := integrable_smooth_comp L (hw t)
  have h_grad := (memLp_gradient_comp L (hw t)).norm.integrable_sq.const_mul (η t / 4)
  have h_int := integral_mono_ae integrable_condExp
    ((h_loss.sub h_grad).add (integrable_const _))
    (minibatch_conditional_descent h hη hρ h_tight t)
  rw [integral_condExp (ℱ.le t)] at h_int
  refine h_int.trans (le_of_eq ?_)
  rw [integral_add' (h_loss.sub h_grad) (integrable_const _), integral_sub' h_loss h_grad,
    integral_const_mul, integral_const, probReal_univ, one_smul]

end LeanSharp
