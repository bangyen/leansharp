/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Step
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounded Variance Is Necessary

The minibatch rates bound the expected squared gradient norm under a bounded variance. This
module shows that the assumption cannot be dropped. If the noise has infinite second moment,
a single ZSharp step gives an infinite expected squared distance and, on a strongly convex
loss, an infinite expected squared gradient norm. The ascent step has length at most `ρ`
and cannot compensate for the noise in the descent step.

Expectations are lower Lebesgue integrals, which take the value `∞`. The Bochner integral
would return `0` here.

## Main definitions

* `noisyGradient`: the true gradient plus a noise vector.
* `heavyNoise`: the noise `(x^(-1/2) - 2) • e` for `x` uniform on `(0, 1)`.

## Main theorems

* `second_moment_step_eq_top`: the expected squared distance to any point is infinite.
* `second_moment_gradient_eq_top`: so is the expected squared gradient norm on a strongly
  convex loss.
* `integrable_heavyNoise`, `integral_heavyNoise`: `heavyNoise` is integrable with mean zero.
* `second_moment_heavyNoise`: its second moment is infinite.
* `heavyNoise_gradient_eq_top`: the failure for this noise.
-/

namespace LeanSharp

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The gradient field of a minibatch whose error is the vector `ξ` at every point. -/
noncomputable def noisyGradient (L : W ι → ℝ) (ξ : W ι) (v : W ι) : W ι := gradient L v + ξ

/-- One step moves the iterate by at least a multiple of the noise, up to a constant. -/
private lemma norm_noise_le (L : SmoothObjective ι) (ξ w0 v : W ι) {η ρ : ℝ} (π : ι → Λ)
    (Qp : ℝ) (hη : 0 < η) (hρ : 0 ≤ ρ) :
    ‖ξ‖ ≤ 1 / η * ‖zsharpMinibatchStep (noisyGradient L.toFun ξ) w0 η ρ π Qp - v‖ +
      (‖w0 - v‖ / η + ‖gradient L.toFun w0‖ + (L.smoothness : ℝ) * ρ) := by
  set ε := zsharpAscent (noisyGradient L.toFun ξ w0) π ρ Qp with hε
  set w1 := zsharpMinibatchStep (noisyGradient L.toFun ξ) w0 η ρ π Qp with hw
  have h_step : w1 = w0 - η • (gradient L.toFun (w0 + ε) + ξ) := rfl
  have h_noise : ξ = (1 / η) • (w0 - v) - (1 / η) • (w1 - v) - gradient L.toFun (w0 + ε) := by
    rw [h_step, ← smul_sub, show w0 - v - (w0 - η • (gradient L.toFun (w0 + ε) + ξ) - v) =
      η • (gradient L.toFun (w0 + ε) + ξ) by abel, smul_smul, one_div_mul_cancel hη.ne',
      one_smul, add_sub_cancel_left]
  have h_grad : ‖gradient L.toFun (w0 + ε)‖ ≤
      ‖gradient L.toFun w0‖ + (L.smoothness : ℝ) * ρ := by
    have h_lip := L.lipschitz.norm_sub_le (w0 + ε) w0
    rw [add_sub_cancel_left] at h_lip
    have h_len := mul_le_mul_of_nonneg_left (norm_zsharpAscent_le
      (noisyGradient L.toFun ξ w0) π ρ Qp hρ) L.smoothness.coe_nonneg
    have h_tri := norm_add_le (gradient L.toFun w0)
      (gradient L.toFun (w0 + ε) - gradient L.toFun w0)
    rw [add_sub_cancel] at h_tri
    linarith
  have h_scale (x : W ι) : ‖(1 / η) • x‖ = 1 / η * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hη.le)]
  have h_first := norm_sub_le ((1 / η) • (w0 - v) - (1 / η) • (w1 - v))
    (gradient L.toFun (w0 + ε))
  have h_second := norm_sub_le ((1 / η) • (w0 - v)) ((1 / η) • (w1 - v))
  rw [← h_noise] at h_first
  rw [h_scale, h_scale] at h_second
  rw [div_eq_inv_mul ‖w0 - v‖ η, ← one_div]
  linarith

/-- **Infinite Distance After One Step**: for a smooth loss and noise with infinite second
moment, the expected squared distance of the first iterate to any point `v` is infinite, for
every learning rate `η > 0` and radius `ρ ≥ 0`. -/
theorem second_moment_step_eq_top [IsFiniteMeasure μ] (L : SmoothObjective ι) (ξ : Ω → W ι)
    (w0 v : W ι) {η ρ : ℝ} (π : ι → Λ) (Qp : ℝ) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (h_inf : ∫⁻ ω, ENNReal.ofReal (‖ξ ω‖ ^ 2) ∂μ = ⊤) :
    ∫⁻ ω, ENNReal.ofReal
      (‖zsharpMinibatchStep (noisyGradient L.toFun (ξ ω)) w0 η ρ π Qp - v‖ ^ 2) ∂μ = ⊤ := by
  by_contra h_fin
  set C := ‖w0 - v‖ / η + ‖gradient L.toFun w0‖ + (L.smoothness : ℝ) * ρ
  have h_point (ω : Ω) : ENNReal.ofReal (‖ξ ω‖ ^ 2) ≤
      ENNReal.ofReal (2 * (1 / η) ^ 2) * ENNReal.ofReal
        (‖zsharpMinibatchStep (noisyGradient L.toFun (ξ ω)) w0 η ρ π Qp - v‖ ^ 2) +
        ENNReal.ofReal (2 * C ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set D := ‖zsharpMinibatchStep (noisyGradient L.toFun (ξ ω)) w0 η ρ π Qp - v‖
    have h_sq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_noise_le L (ξ ω) w0 v π Qp hη hρ) 2
    linarith [sq_nonneg (1 / η * D - C)]
  refine absurd h_inf (ne_top_of_le_ne_top ?_ (lintegral_mono h_point))
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_fin,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩

/-- **Infinite Gradient After One Step**: on a strongly convex loss with a critical point,
the expected squared gradient norm of the first iterate is infinite as well. A bound of the
form of `minibatch_nonconvex_rate` is therefore impossible for this noise. -/
theorem second_moment_gradient_eq_top [IsFiniteMeasure μ] (L : StronglyConvexObjective ι)
    (ξ : Ω → W ι) (w0 w_star : W ι) {η ρ : ℝ} (π : ι → Λ) (Qp : ℝ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (h_crit : gradient L.toFun w_star = 0)
    (h_inf : ∫⁻ ω, ENNReal.ofReal (‖ξ ω‖ ^ 2) ∂μ = ⊤) :
    ∫⁻ ω, ENNReal.ofReal (‖gradient L.toFun
      (zsharpMinibatchStep (noisyGradient L.toFun (ξ ω)) w0 η ρ π Qp)‖ ^ 2) ∂μ = ⊤ := by
  have h_mu : 0 < L.μ := L.strongly_convex.1
  have h_grow (w : W ι) : L.μ * ‖w - w_star‖ ≤ ‖gradient L.toFun w‖ := by
    have h_mono := gradient_strongly_monotone L.strongly_convex w_star w
    rw [h_crit, sub_zero] at h_mono
    have h_cs := h_mono.trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (w - w_star)).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    · rw [pow_two, ← mul_assoc] at h_cs
      exact le_of_mul_le_mul_right h_cs h
  have h_dist := second_moment_step_eq_top L.toSmoothObjective ξ w0 w_star π Qp hη hρ h_inf
  refine top_unique ?_
  calc (⊤ : ENNReal) = ENNReal.ofReal (L.μ ^ 2) * ⊤ :=
        (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos h_mu 2)).ne').symm
    _ = _ := by rw [← h_dist, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (h_grow _) 2)

/-- Noise along `e` whose size is `x^(-1/2) - 2` for `x` uniform on `(0, 1)`. -/
noncomputable def heavyNoise (e : W ι) (x : ℝ) : W ι := (x ^ (-(1 / 2) : ℝ) - 2) • e

/-- `heavyNoise` is integrable. -/
theorem integrable_heavyNoise (e : W ι) :
    Integrable (heavyNoise e) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h_pow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)
  exact (h_pow.sub (integrable_const 2)).smul_const e

/-- `heavyNoise` has mean zero. -/
theorem integral_heavyNoise (e : W ι) : ∫ x in Ioo (0 : ℝ) 1, heavyNoise e x = 0 := by
  have h_pow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)
  have h_int : ∫ x in Ioo (0 : ℝ) 1, x ^ (-(1 / 2) : ℝ) = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num))]
    norm_num
  unfold heavyNoise
  rw [integral_smul_const, integral_sub h_pow (integrable_const 2), h_int, setIntegral_const]
  simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one,
    one_smul, sub_self, zero_smul]

/-- The second moment of `heavyNoise` is infinite. -/
theorem second_moment_heavyNoise {e : W ι} (he : e ≠ 0) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖heavyNoise e x‖ ^ 2) = ⊤ := by
  by_contra h_fin
  have h_norm : 0 < ‖e‖ ^ 2 := pow_pos (norm_pos_iff.mpr he) 2
  have h_cont : Measurable (heavyNoise e) := by
    unfold heavyNoise
    fun_prop
  have h_sq : IntegrableOn (fun x => ‖heavyNoise e x‖ ^ 2) (Ioo 0 1) := by
    refine ⟨(h_cont.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr h_fin
  have h_pow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)
  have h_inv : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) := by
    refine (((h_sq.const_mul (1 / ‖e‖ ^ 2)).add (h_pow.const_mul 4)).sub
      (integrable_const 4)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h_square : x ^ (-1 : ℝ) = (x ^ (-(1 / 2) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
      norm_num
    change 1 / ‖e‖ ^ 2 * ‖(x ^ (-(1 / 2) : ℝ) - 2) • e‖ ^ 2 + 4 * x ^ (-(1 / 2) : ℝ) - 4 = _
    rw [h_square, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h_inv) (lt_irrefl _)

/-- **A Concrete Failure**: with the integrable, mean-zero `heavyNoise`, one ZSharp step on
any strongly convex loss has infinite expected squared gradient norm. -/
theorem heavyNoise_gradient_eq_top (L : StronglyConvexObjective ι) {e : W ι} (he : e ≠ 0)
    (w0 w_star : W ι) {η ρ : ℝ} (π : ι → Λ) (Qp : ℝ) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (h_crit : gradient L.toFun w_star = 0) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖gradient L.toFun
      (zsharpMinibatchStep (noisyGradient L.toFun (heavyNoise e x)) w0 η ρ π Qp)‖ ^ 2) = ⊤ :=
  second_moment_gradient_eq_top L (heavyNoise e) w0 w_star π Qp hη hρ h_crit
    (second_moment_heavyNoise he)

end LeanSharp
