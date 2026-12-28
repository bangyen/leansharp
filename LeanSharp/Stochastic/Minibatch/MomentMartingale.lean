/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.MomentContraction

/-!
# Moments of Sums of Mean-Zero Steps

The nonconvex rate sums the noise along a run before taking expectations. This module bounds
the `p`-th moment of such a sum by the sum of the `p`-th moments, for $1 \le p \le 2$, and
applies it to the inner products of the gradient with the noise.

## Main definitions

* `ConditionalMomentOracle`: `MomentOracle` with the moment bound given the past, and with
  the noise of each step known at the next one.

## Main theorems

* `integral_norm_sum_rpow_le`: $E|\sum_t x_t|^p \le 6 \sum_t E|x_t|^p$ for mean-zero steps.
* `integrable_mul_of_condExp_le`: a product with a factor of bounded conditional mean.
* `memLp_gradient_noise` (on `ConditionalMomentOracle`): the `p`-th moment of
  $\langle\nabla L(w_t), \xi_t\rangle$ is at most $M E\|\nabla L(w_t)\|^p$.
* `integral_sum_gradient_noise_le` (on `ConditionalMomentOracle`): the bound for their sum.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasureSpace Ω]

/-- **Conditional Moment Oracle**: the assumptions of `MomentOracle`, with the `p`-th moment
bounded by `M` given the past, and with the noise of step `t` determined at step `t + 1`. -/
structure ConditionalMomentOracle (L : SmoothObjective ι) (G : ℕ → Ω → W ι → W ι)
    (w : ℕ → Ω → W ι) (ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace) (p M : ℝ) : Prop
    extends MomentOracle L G w ℱ p M where
  /-- The noise of a step is known at the next step. -/
  noise_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (minibatchNoise L.toFun G w t)
  /-- The conditional `p`-th moment is at most `M`. -/
  noise_conditional : ∀ t,
    ℙ[fun ω => ‖minibatchNoise L.toFun G w t ω‖ ^ p | ℱ t] ≤ᵐ[ℙ] fun _ => M

variable [IsProbabilityMeasure (volume : Measure Ω)] {p M : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Sums of Mean-Zero Steps**: if each `x t` is known at time `t + 1` and has mean zero
given the past, then $E|\sum_t x_t|^p \le 6 \sum_t E|x_t|^p$ for $1 \le p \le 2$. -/
theorem integral_norm_sum_rpow_le {x : ℕ → Ω → ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (h_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (x t))
    (h_mem : ∀ t, MemLp (x t) (ENNReal.ofReal p) ℙ) (h_mean : ∀ t, ℙ[x t | ℱ t] =ᵐ[ℙ] 0)
    (T : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, x t ω‖ ^ p ∂ℙ ≤
      6 * ∑ t ∈ Finset.range T, ∫ ω, ‖x t ω‖ ^ p ∂ℙ := by
  have hp0 : 0 ≤ p := by linarith
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, mul_zero,
      Real.zero_rpow (by linarith : p ≠ 0), integral_zero, le_refl]
  | succ T ih =>
    have hS_mem : MemLp (fun ω => ∑ t ∈ Finset.range T, x t ω) (ENNReal.ofReal p) ℙ :=
      memLp_finset_sum _ fun t _ => h_mem t
    have hS_meas : StronglyMeasurable[ℱ T] fun ω => ∑ t ∈ Finset.range T, x t ω :=
      Finset.stronglyMeasurable_fun_sum _ fun t ht =>
        (h_meas t).mono (ℱ.mono (Finset.mem_range.mp ht))
    have h_old := integrable_rpow_of_memLp hp0 hS_mem
    have h_new := (integrable_rpow_of_memLp hp0 (h_mem T)).const_mul 6
    have h_cross := (integrable_inner_powerDirection hp1 hS_mem (h_mem T)).const_mul p
    have h_total := integrable_rpow_of_memLp hp0 (hS_mem.add (h_mem T))
    have h_int := integral_mono h_total ((h_old.add h_cross).add h_new) fun ω =>
      norm_add_rpow_le (∑ t ∈ Finset.range T, x t ω) (x T ω) hp1 hp2
    have h_split := integral_add (h_old.add h_cross) h_new
    have h_split_main := integral_add h_old h_cross
    rw [integral_const_mul,
      integral_inner_powerDirection_eq_zero hp1 hS_meas hS_mem (h_mem T) (h_mean T),
      mul_zero, add_zero] at h_split_main
    rw [integral_const_mul] at h_split
    simp only [Finset.sum_range_succ]
    have h_bound := h_int.trans (h_split.trans (congrArg (· + _) h_split_main)).le
    refine h_bound.trans ?_
    rw [mul_add]
    exact add_le_add_left ih _

/-- **Product With Bounded Conditional Mean**: if `f` is determined by the past and the
conditional mean of `g` is at most `M`, then $E[f g] \le M E[f]$ for nonnegative `f`, `g`. -/
theorem integrable_mul_of_condExp_le {f g : Ω → ℝ} {t : ℕ} (hf : StronglyMeasurable[ℱ t] f)
    (hf0 : 0 ≤ f) (hf_int : Integrable f ℙ) (hg0 : 0 ≤ g) (hg_int : Integrable g ℙ)
    (hM : 0 ≤ M) (h_cond : ℙ[g | ℱ t] ≤ᵐ[ℙ] fun _ => M) :
    Integrable (fun ω => f ω * g ω) ℙ ∧ ∫ ω, f ω * g ω ∂ℙ ≤ M * ∫ ω, f ω ∂ℙ := by
  set ν := (ℙ : Measure Ω).withDensity fun ω => ENNReal.ofReal (g ω) with hν
  have h_trim : ν.trim (ℱ.le t) ≤ ENNReal.ofReal M • (ℙ : Measure Ω).trim (ℱ.le t) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    have hs' := ℱ.le t s hs
    rw [Measure.smul_apply, trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs, hν,
      withDensity_apply _ hs', ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (Filter.Eventually.of_forall hg0), ← setIntegral_condExp (ℱ.le t) hg_int hs]
    have h_le : ∫ ω in s, (ℙ[g | ℱ t]) ω ∂ℙ ≤ M * (ℙ : Measure Ω).real s := by
      refine (setIntegral_mono_ae integrable_condExp.integrableOn
        (integrable_const M).integrableOn h_cond).trans (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    refine (ENNReal.ofReal_le_ofReal h_le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hM, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      smul_eq_mul]
  have hf_meas : Measurable[ℱ t] fun ω => ENNReal.ofReal (f ω) := hf.measurable.ennreal_ofReal
  have h_lint : ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂ℙ ≤ ENNReal.ofReal (M * ∫ ω, f ω ∂ℙ) := by
    calc ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂ℙ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂ν := by
          rw [hν, lintegral_withDensity_eq_lintegral_mul₀
            hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
            (hf_meas.mono (ℱ.le t) le_rfl).aemeasurable]
          refine lintegral_congr fun ω => ?_
          rw [Pi.mul_apply, mul_comm (f ω), ENNReal.ofReal_mul (hg0 ω)]
      _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂(ν.trim (ℱ.le t)) := (lintegral_trim _ hf_meas).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω)
          ∂(ENNReal.ofReal M • (ℙ : Measure Ω).trim (ℱ.le t)) := lintegral_mono' h_trim le_rfl
      _ = ENNReal.ofReal (M * ∫ ω, f ω ∂ℙ) := by
          rw [lintegral_smul_measure, lintegral_trim _ hf_meas, ENNReal.ofReal_mul hM,
            ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf0),
            smul_eq_mul]
  have h_nonneg : 0 ≤ᵐ[ℙ] fun ω => f ω * g ω :=
    Filter.Eventually.of_forall fun ω => mul_nonneg (hf0 ω) (hg0 ω)
  have h_int : Integrable (fun ω => f ω * g ω) ℙ :=
    ⟨hf_int.aestronglyMeasurable.mul hg_int.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h_nonneg).mpr (h_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h_int, (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hM (integral_nonneg hf0))).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal h_int h_nonneg]

variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w : ℕ → Ω → W ι}

/-- The inner product of the gradient with the noise is in $L^p$, and its `p`-th moment is
at most $M E\|\nabla L(w_t)\|^p$. -/
theorem ConditionalMomentOracle.memLp_gradient_noise
    (h : ConditionalMomentOracle L G w ℱ p M) (hp : 1 ≤ p) (hM : 0 ≤ M) {t : ℕ}
    (hw : MemLp (w t) (ENNReal.ofReal p) ℙ) :
    MemLp (fun ω => (inner ℝ (gradient L.toFun (w t ω)) (minibatchNoise L.toFun G w t ω) : ℝ))
        (ENNReal.ofReal p) ℙ ∧
      ∫ ω, ‖(inner ℝ (gradient L.toFun (w t ω)) (minibatchNoise L.toFun G w t ω) : ℝ)‖ ^ p
        ∂ℙ ≤ M * ∫ ω, ‖gradient L.toFun (w t ω)‖ ^ p ∂ℙ := by
  have hp0 : 0 < p := by linarith
  have h_grad := memLp_gradient_comp L hw
  have h_grad_meas := L.lipschitz.continuous.comp_stronglyMeasurable (h.adapted t)
  obtain ⟨h_int, h_le⟩ := integrable_mul_of_condExp_le
    (f := fun ω => ‖gradient L.toFun (w t ω)‖ ^ p)
    (h_grad_meas.norm.measurable.pow_const p).stronglyMeasurable
    (fun ω => Real.rpow_nonneg (norm_nonneg _) p) (integrable_rpow_of_memLp hp0.le h_grad)
    (fun ω => Real.rpow_nonneg (norm_nonneg _) p)
    (integrable_rpow_of_memLp hp0.le (h.noise_memLp t)) hM (h.noise_conditional t)
  have h_meas := h_grad.aestronglyMeasurable.inner (𝕜 := ℝ) (h.noise_memLp t).aestronglyMeasurable
  have h_point (ω : Ω) :
      ‖(inner ℝ (gradient L.toFun (w t ω)) (minibatchNoise L.toFun G w t ω) : ℝ)‖ ^ p ≤
        ‖gradient L.toFun (w t ω)‖ ^ p * ‖minibatchNoise L.toFun G w t ω‖ ^ p := by
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_inner_le_norm _ _) hp0.le
  have h_pow : Integrable (fun ω => ‖(inner ℝ (gradient L.toFun (w t ω))
      (minibatchNoise L.toFun G w t ω) : ℝ)‖ ^ p) ℙ := by
    refine h_int.mono' (h_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact h_point ω
  refine ⟨?_, (integral_mono h_pow h_int h_point).trans h_le⟩
  rw [← integrable_norm_rpow_iff h_meas (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  exact h_pow

/-- **Linear Noise Term**: the inner products of gradient and noise along a run satisfy
$E|\sum_t \langle\nabla L(w_t), \xi_t\rangle|^p \le 6M \sum_t E\|\nabla L(w_t)\|^p$. -/
theorem ConditionalMomentOracle.integral_sum_gradient_noise_le
    (h : ConditionalMomentOracle L G w ℱ p M) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hM : 0 ≤ M)
    (hw : ∀ t, MemLp (w t) (ENNReal.ofReal p) ℙ) (T : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, (inner ℝ (gradient L.toFun (w t ω))
        (minibatchNoise L.toFun G w t ω) : ℝ)‖ ^ p ∂ℙ ≤
      6 * (M * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient L.toFun (w t ω)‖ ^ p ∂ℙ) := by
  have h_step (t : ℕ) := h.memLp_gradient_noise hp1 hM (hw t)
  have h_one : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1
  have h_grad_meas (t : ℕ) := L.lipschitz.continuous.comp_stronglyMeasurable (h.adapted t)
  have h_mean (t : ℕ) : ℙ[fun ω => (inner ℝ (gradient L.toFun (w t ω))
      (minibatchNoise L.toFun G w t ω) : ℝ) | ℱ t] =ᵐ[ℙ] 0 := by
    refine (condExp_bilin_of_stronglyMeasurable_left (μ := ℙ) (m := ℱ t) (innerSL ℝ)
      (h_grad_meas t) ((h_step t).1.integrable h_one)
      ((h.noise_memLp t).integrable h_one)).trans ?_
    filter_upwards [h.noise_mean t] with ω hω
    rw [hω, Pi.zero_apply, map_zero, Pi.zero_apply]
  refine (integral_norm_sum_rpow_le hp1 hp2 (fun t => ((h_grad_meas t).mono
    (ℱ.mono t.le_succ)).inner (h.noise_adapted t)) (fun t => (h_step t).1) h_mean T).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 6)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => (h_step t).2

end LeanSharp
