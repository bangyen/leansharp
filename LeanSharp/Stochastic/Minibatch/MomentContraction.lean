/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Integrability
import LeanSharp.Stochastic.Minibatch.MomentStep
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Strongly Convex Contraction in a Weaker Moment

This module takes the expectation of `minibatch_step_distance_rpow`. The noise needs mean
zero and a bounded `p`-th moment for some $1 \le p \le 2$; for $p < 2$ its variance may be
infinite.

## Main definitions

* `MomentOracle`: the oracle assumptions with a `p`-th moment in place of the variance.

## Main theorems

* `momentOracle` (on `MinibatchOracle`): bounded variance is the case $p = 2$.
* `norm_powerDirection_le`: $\|a\|^{p-2} a$ has norm at most $\|a\|^{p-1}$.
* `integrable_rpow_of_memLp`: a vector in $L^p$ has an integrable `p`-th power.
* `integrable_inner_powerDirection`: the term linear in the noise is integrable.
* `integral_inner_powerDirection_eq_zero`: it averages to zero for mean-zero noise.
* `integral_inner_noise` (on `MomentOracle`): the same for the gradient noise.
* `memLp_iterate` (on `MomentOracle`): every iterate is in $L^p$.
* `minibatch_expected_contraction_rpow`: the contraction in expectation.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω]

/-- **Moment Oracle**: the assumptions of `MinibatchOracle` with the variance bound replaced
by a bound `M` on the `p`-th moment of the noise. -/
structure MomentOracle (L : SmoothObjective ι) (G : ℕ → Ω → W ι → W ι) (w : ℕ → Ω → W ι)
    (ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace) (p M : ℝ) : Prop where
  /-- Each minibatch loss is as smooth as the full loss. -/
  sample_lipschitz : ∀ t ω, LipschitzWith L.smoothness (G t ω)
  /-- The iterate is determined by the past. -/
  adapted : ∀ t, StronglyMeasurable[ℱ t] (w t)
  /-- The noise has a finite `p`-th moment. -/
  noise_memLp : ∀ t, MemLp (minibatchNoise L.toFun G w t) (ENNReal.ofReal p) ℙ
  /-- The minibatch gradient is conditionally unbiased. -/
  noise_mean : ∀ t, ℙ[minibatchNoise L.toFun G w t | ℱ t] =ᵐ[ℙ] 0
  /-- The `p`-th moment is at most `M`. -/
  noise_moment : ∀ t, ∫ ω, ‖minibatchNoise L.toFun G w t ω‖ ^ p ∂ℙ ≤ M

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm of `powerDirection` is at most $\|a\|^{p-1}$. -/
lemma norm_powerDirection_le (p : ℝ) (a : E) : ‖powerDirection p a‖ ≤ ‖a‖ ^ (p - 1) := by
  rw [powerDirection, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact Real.rpow_nonneg le_rfl _
  · rw [← Real.rpow_add_one h.ne', show p - 2 + 1 = p - 1 by ring]

variable [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : StronglyConvexObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 w_star : W ι}
variable {π : ι → Λ} {Qp p M : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

omit [InnerProductSpace ℝ E] in
/-- The `p`-th power of the norm of a vector in $L^p$ is integrable. -/
lemma integrable_rpow_of_memLp {f : Ω → E} (hp : 0 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) ℙ) : Integrable (fun ω => ‖f ω‖ ^ p) ℙ := by
  have h := hf.integrable_norm_rpow'
  rwa [ENNReal.toReal_ofReal hp] at h

/-- For `f` and `g` in $L^p$, the inner product of $\|f\|^{p-2} f$ with `g` is integrable. -/
lemma integrable_inner_powerDirection {f g : Ω → E} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) ℙ) (hg : MemLp g (ENNReal.ofReal p) ℙ) :
    Integrable (fun ω => (inner ℝ (powerDirection p (f ω)) (g ω) : ℝ)) ℙ := by
  have hp0 : 0 ≤ p := by linarith
  have h_meas : AEStronglyMeasurable (fun ω => powerDirection p (f ω)) ℙ :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  refine ((integrable_rpow_of_memLp hp0 hf).add (integrable_rpow_of_memLp hp0 hg)).mono'
    (h_meas.inner hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
  have hF := norm_nonneg (f ω)
  have hN := norm_nonneg (g ω)
  have h_cs := (norm_inner_le_norm (𝕜 := ℝ) (powerDirection p (f ω)) (g ω)).trans
    (mul_le_mul_of_nonneg_right (norm_powerDirection_le p (f ω)) hN)
  refine h_cs.trans ?_
  change _ ≤ ‖f ω‖ ^ p + ‖g ω‖ ^ p
  rcases le_total ‖f ω‖ ‖g ω‖ with h | h
  · have h_mul := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hF h (by linarith : 0 ≤ p - 1)) hN
    rw [rpow_sub_one_mul_self hN hp] at h_mul
    linarith [Real.rpow_nonneg hF p]
  · have h_mul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hF (p - 1))
    rw [rpow_sub_one_mul_self hF hp] at h_mul
    linarith [Real.rpow_nonneg hN p]

/-- **Bounded Variance Is the Case `p = 2`**. -/
theorem MinibatchOracle.momentOracle {L : SmoothObjective ι} {w : ℕ → Ω → W ι} {σsq : ℝ}
    (h : MinibatchOracle L G w ℱ σsq) : MomentOracle L G w ℱ 2 σsq where
  sample_lipschitz := h.sample_lipschitz
  adapted := h.adapted
  noise_memLp t := by
    rw [ENNReal.ofReal_ofNat]
    exact h.noise_memLp t
  noise_mean := h.noise_mean
  noise_moment t := by
    simp only [Real.rpow_two]
    rw [← integral_condExp (ℱ.le t)]
    refine (integral_mono_ae integrable_condExp (integrable_const σsq)
      (h.noise_variance t)).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]

/-- **Iterates in $L^p$** under a `MomentOracle`. -/
theorem MomentOracle.memLp_iterate {L : SmoothObjective ι} {η ρ : ℕ → ℝ}
    (h : MomentOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ p M)
    (hρ : ∀ t, 0 ≤ ρ t) (t : ℕ) :
    MemLp (zsharpMinibatchSequence G w0 η ρ π Qp t) (ENNReal.ofReal p) ℙ :=
  memLp_iterate_of_noise h.sample_lipschitz h.adapted h.noise_memLp hρ t

/-- A vector `g` in $L^p$ with conditional mean zero averages to zero against
$\|a\|^{p-2} a$ for every `a` in $L^p$ determined by the past. -/
lemma integral_inner_powerDirection_eq_zero [CompleteSpace E] (hp : 1 ≤ p) {t : ℕ}
    {a g : Ω → E} (ha_meas : StronglyMeasurable[ℱ t] a) (ha : MemLp a (ENNReal.ofReal p) ℙ)
    (hg : MemLp g (ENNReal.ofReal p) ℙ) (h_mean : ℙ[g | ℱ t] =ᵐ[ℙ] 0) :
    ∫ ω, (inner ℝ (powerDirection p (a ω)) (g ω) : ℝ) ∂ℙ = 0 := by
  have h_dir : StronglyMeasurable[ℱ t] fun ω => powerDirection p (a ω) :=
    (ha_meas.norm.measurable.pow_const (p - 2)).stronglyMeasurable.smul ha_meas
  have h_pull := condExp_bilin_of_stronglyMeasurable_left (μ := ℙ) (m := ℱ t) (innerSL ℝ)
    h_dir (integrable_inner_powerDirection hp ha hg)
    (hg.integrable (ENNReal.one_le_ofReal.mpr hp))
  have h_zero : ℙ[fun ω => (inner ℝ (powerDirection p (a ω)) (g ω) : ℝ) | ℱ t]
      =ᵐ[ℙ] fun _ => 0 := by
    refine h_pull.trans ?_
    filter_upwards [h_mean] with ω hω
    rw [hω, Pi.zero_apply, map_zero]
  rw [← integral_condExp (ℱ.le t), integral_congr_ae h_zero, integral_zero]

/-- **Orthogonality**: the noise averages to zero against $\|a\|^{p-2} a$ for every `a` in
$L^p$ determined by the past. -/
theorem MomentOracle.integral_inner_noise {L : SmoothObjective ι} {w : ℕ → Ω → W ι}
    (h : MomentOracle L G w ℱ p M) (hp : 1 ≤ p) {t : ℕ} {a : Ω → W ι}
    (ha_meas : StronglyMeasurable[ℱ t] a) (ha : MemLp a (ENNReal.ofReal p) ℙ) :
    ∫ ω, (inner ℝ (powerDirection p (a ω)) (minibatchNoise L.toFun G w t ω) : ℝ) ∂ℙ = 0 :=
  integral_inner_powerDirection_eq_zero hp ha_meas ha (h.noise_memLp t) (h.noise_mean t)

/-- **Expected Contraction in a Weaker Moment**: for $\eta_t K^2 \le \mu$ and
$\eta_t\mu \le 1$,
$$E\|w_{t+1} - w^*\|^p \le (1 - \tfrac{\eta_t\mu}{2}) E\|w_t - w^*\|^p
  + \tfrac{\eta_t\mu}{2} (2K\rho_t/\mu)^p + 12\eta_t^p M.$$ -/
theorem minibatch_expected_contraction_rpow {η ρ : ℕ → ℝ}
    (h : MomentOracle L.toSmoothObjective G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ p M)
    (h_crit : gradient L.toFun w_star = 0) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hη : ∀ t, 0 < η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ^ 2 ≤ L.μ) (h_rate : ∀ t, η t * L.μ ≤ 1)
    (t : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 η ρ π Qp (t + 1) ω - w_star‖ ^ p] ≤
      (1 - η t * L.μ / 2) *
          𝔼[fun ω => ‖zsharpMinibatchSequence G w0 η ρ π Qp t ω - w_star‖ ^ p] +
        η t * L.μ / 2 * (2 * (L.smoothness : ℝ) * ρ t / L.μ) ^ p + 12 * η t ^ p * M := by
  have hp0 : 0 ≤ p := by linarith
  have hw := h.memLp_iterate hρ
  set w := zsharpMinibatchSequence G w0 η ρ π Qp
  have h_const : MemLp (fun _ : Ω => w_star) (ENNReal.ofReal p) ℙ := memLp_const w_star
  have h_dist (s : ℕ) : Integrable (fun ω => ‖w s ω - w_star‖ ^ p) ℙ :=
    integrable_rpow_of_memLp hp0 ((hw s).sub h_const)
  have ha_mem : MemLp (fun ω => w t ω - w_star - η t • gradient L.toFun (w t ω))
      (ENNReal.ofReal p) ℙ :=
    ((hw t).sub h_const).sub
      ((memLp_gradient_comp L.toSmoothObjective (hw t)).const_smul (η t))
  have ha_meas : StronglyMeasurable[ℱ t]
      fun ω => w t ω - w_star - η t • gradient L.toFun (w t ω) :=
    ((h.adapted t).sub stronglyMeasurable_const).sub
      ((L.lipschitz.continuous.comp_stronglyMeasurable (h.adapted t)).const_smul (η t))
  have h_cross := (integrable_inner_powerDirection hp1 ha_mem (h.noise_memLp t)).const_mul
    (-((1 - η t * L.μ / 2) ^ (1 - p) * p * η t))
  have h_tail := (integrable_rpow_of_memLp hp0 (h.noise_memLp t)).const_mul (12 * η t ^ p)
  have h_scaled := (h_dist t).const_mul (1 - η t * L.μ / 2)
  have h_floor : Integrable (fun _ : Ω =>
      η t * L.μ / 2 * (2 * (L.smoothness : ℝ) * ρ t / L.μ) ^ p) ℙ := integrable_const _
  have h_int := integral_mono (h_dist (t + 1)) ((h_scaled.add h_floor).add
    (h_cross.add h_tail)) fun ω => minibatch_step_distance_rpow L (G t ω)
      (h.sample_lipschitz t ω) (w t ω) w_star π Qp h_crit (hη t) (hρ t) (h_tight t)
      (h_rate t) hp1 hp2
  have h_split := integral_add (h_scaled.add h_floor) (h_cross.add h_tail)
  have h_split_main := integral_add h_scaled h_floor
  have h_split_noise := integral_add h_cross h_tail
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h_split_main
  rw [integral_const_mul, integral_const_mul, h.integral_inner_noise hp1 ha_meas ha_mem,
    mul_zero, zero_add] at h_split_noise
  refine (h_int.trans h_split.le).trans (add_le_add h_split_main.le ?_)
  refine h_split_noise.le.trans (mul_le_mul_of_nonneg_left (h.noise_moment t) ?_)
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hη t).le p)

end LeanSharp
