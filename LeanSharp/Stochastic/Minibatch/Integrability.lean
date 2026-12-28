/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Step
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integrability of the Minibatch Iterates

This module exists so that the descent and rate theorems need no integrability
hypotheses. Square-integrable noise and a deterministic start make every iterate square
integrable, and smoothness then controls the loss and its gradient.

## Main theorems

* `norm_gradient_le_affine`: a smooth gradient grows at most linearly.
* `abs_smooth_le_quadratic`: a smooth loss grows at most quadratically.
* `memLp_gradient_comp`, `integrable_smooth_comp`: the gradient and the loss along a
  square-integrable process are square integrable and integrable respectively.
* `integrable_inner_of_memLp`: inner products of square-integrable vectors are integrable.
* `memLp_iterate` (on `MinibatchOracle`): every iterate is square integrable.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- **Linear Gradient Growth** for a smooth objective. -/
lemma norm_gradient_le_affine (L : SmoothObjective ι) (w : W ι) :
    ‖gradient L.toFun w‖ ≤ ‖gradient L.toFun 0‖ + (L.smoothness : ℝ) * ‖w‖ := by
  have h_lip := L.lipschitz.norm_sub_le w 0
  rw [sub_zero] at h_lip
  have h_tri := norm_add_le (gradient L.toFun 0) (gradient L.toFun w - gradient L.toFun 0)
  rw [add_sub_cancel] at h_tri
  linarith

/-- **Quadratic Loss Growth** for a smooth objective. -/
lemma abs_smooth_le_quadratic (L : SmoothObjective ι) (w : W ι) :
    |L.toFun w| ≤ |L.toFun 0| + ‖gradient L.toFun 0‖ * ‖w‖ +
      3 / 2 * (L.smoothness : ℝ) * ‖w‖ ^ 2 := by
  have h_up := smooth_descent L 0 w
  have h_low := smooth_descent L w (-w)
  rw [zero_add] at h_up
  rw [add_neg_cancel, inner_neg_right, norm_neg] at h_low
  have h_cs0 := real_inner_le_norm (gradient L.toFun 0) w
  have h_cs := neg_le_of_abs_le (abs_real_inner_le_norm (gradient L.toFun w) w)
  have h_cs' := le_of_abs_le (abs_real_inner_le_norm (gradient L.toFun w) w)
  have h_grad := mul_le_mul_of_nonneg_right (norm_gradient_le_affine L w) (norm_nonneg w)
  have h_nonneg : 0 ≤ (L.smoothness : ℝ) * ‖w‖ ^ 2 :=
    mul_nonneg L.smoothness.coe_nonneg (sq_nonneg _)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (L.toFun 0)]
  · linarith [le_abs_self (L.toFun 0)]

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

/-- The gradient of a smooth loss along a square-integrable process is square
integrable. -/
lemma memLp_gradient_comp (L : SmoothObjective ι) {f : Ω → W ι} (hf : MemLp f 2 ℙ) :
    MemLp (fun ω => gradient L.toFun (f ω)) 2 ℙ := by
  have h_lin : MemLp (fun ω => (L.smoothness : ℝ) * ‖f ω‖) 2 ℙ := hf.norm.const_mul _
  have h_const : MemLp (fun _ : Ω => ‖gradient L.toFun 0‖) 2 ℙ := memLp_const _
  exact (h_const.add h_lin).mono'
    (L.lipschitz.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => norm_gradient_le_affine L (f ω))

/-- A smooth loss along a square-integrable process is integrable. -/
lemma integrable_smooth_comp (L : SmoothObjective ι) {f : Ω → W ι} (hf : MemLp f 2 ℙ) :
    Integrable (fun ω => L.toFun (f ω)) ℙ := by
  have h_const : Integrable (fun _ : Ω => |L.toFun 0|) ℙ := integrable_const _
  have h_lin : Integrable (fun ω => ‖gradient L.toFun 0‖ * ‖f ω‖) ℙ :=
    (hf.norm.integrable one_le_two).const_mul _
  have h_quad : Integrable (fun ω => 3 / 2 * (L.smoothness : ℝ) * ‖f ω‖ ^ 2) ℙ :=
    hf.norm.integrable_sq.const_mul _
  exact ((h_const.add h_lin).add h_quad).mono'
    (L.differentiable.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => abs_smooth_le_quadratic L (f ω))

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- The inner product of two square-integrable vectors is integrable. -/
lemma integrable_inner_of_memLp {f g : Ω → W ι} (hf : MemLp f 2 ℙ) (hg : MemLp g 2 ℙ) :
    Integrable (fun ω => (inner ℝ (f ω) (g ω) : ℝ)) ℙ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => norm_inner_le_norm (f ω) (g ω))

variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 : W ι} {η ρ : ℕ → ℝ}
variable {π : ι → Λ} {Qp σsq : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Square-Integrable Iterates**: by induction from the deterministic start. -/
theorem MinibatchOracle.memLp_iterate
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hρ : ∀ t, 0 ≤ ρ t) (t : ℕ) :
    MemLp (zsharpMinibatchSequence G w0 η ρ π Qp t) 2 ℙ := by
  induction t with
  | zero => exact memLp_const w0
  | succ t ih =>
    set w := zsharpMinibatchSequence G w0 η ρ π Qp with hw
    have h_rad_mem : MemLp (fun _ : Ω => (L.smoothness : ℝ) * ρ t) 2 ℙ := memLp_const _
    have h_step_mem : MemLp (fun ω => |η t| * (‖minibatchNoise L.toFun G w t ω‖ +
        ‖gradient L.toFun (w t ω)‖ + (L.smoothness : ℝ) * ρ t)) 2 ℙ :=
      (((h.noise_memLp t).norm.add (memLp_gradient_comp L ih).norm).add h_rad_mem).const_mul _
    have h_dom := ih.norm.add h_step_mem
    refine h_dom.mono' ((h.adapted (t + 1)).mono (ℱ.le _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have h_step : w (t + 1) ω =
        w t ω - η t • G t ω (w t ω + zsharpAscent (G t ω (w t ω)) π (ρ t) Qp) := rfl
    have h_lip := (h.sample_lipschitz t ω).norm_sub_le
      (w t ω + zsharpAscent (G t ω (w t ω)) π (ρ t) Qp) (w t ω)
    rw [add_sub_cancel_left] at h_lip
    have h_rad := mul_le_mul_of_nonneg_left
      (norm_zsharpAscent_le (G t ω (w t ω)) π (ρ t) Qp (hρ t)) L.smoothness.coe_nonneg
    have h_split := norm_add₃_le (a := minibatchNoise L.toFun G w t ω)
      (b := gradient L.toFun (w t ω))
      (c := G t ω (w t ω + zsharpAscent (G t ω (w t ω)) π (ρ t) Qp) - G t ω (w t ω))
    rw [minibatchNoise, sub_add_cancel, add_sub_cancel, ← minibatchNoise] at h_split
    rw [h_step]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

end LeanSharp
