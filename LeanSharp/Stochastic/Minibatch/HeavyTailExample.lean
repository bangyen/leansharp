/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.AscentMeasurable
import LeanSharp.Stochastic.Minibatch.InfiniteVariance
import LeanSharp.Stochastic.Minibatch.MomentNonconvex
import LeanSharp.Stochastic.Minibatch.MomentRate
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Convergence With Infinite Variance in Every Minibatch

This module shows that the assumptions of `moment_strongly_convex_rate` hold for noise of
infinite variance. Every minibatch adds an independent copy of `heavyNoise` to the gradient.
The expected squared distance is infinite after one step, yet $E\|w_T - w^*\|^p$ tends to
zero for every $1 < p < 2$ when the radius decays.

## Main definitions

* `SampleSpace`: independent uniform draws from `(0, 1)`, one per minibatch.
* `pastDraws`: the information in the draws before step `t`.
* `heavyGradient`: the gradient plus `heavyNoise` at draw `t`.

## Main theorems

* `memLp_heavyNoise`: `heavyNoise` has a finite `p`-th moment for $1 \le p < 2$.
* `heavyGradient_momentOracle`: `heavyGradient` satisfies `MomentOracle`.
* `heavyGradient_conditionalMomentOracle`: it satisfies `ConditionalMomentOracle` too.
* `heavyGradient_converges`: infinite second moment and convergence in the `p`-th.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory Set

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- One independent uniform draw from `(0, 1)` per minibatch. -/
def SampleSpace : Type := ℕ → ℝ

private instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

noncomputable instance : MeasureSpace SampleSpace where
  toMeasurableSpace := MeasurableSpace.pi
  volume := Measure.infinitePi fun _ : ℕ => volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure (volume : Measure SampleSpace) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi fun _ : ℕ => volume.restrict (Ioo (0 : ℝ) 1)))

/-- Draw `t` is uniform on `(0, 1)`. -/
private lemma measurePreserving_draw (t : ℕ) : MeasurePreserving (fun ω : SampleSpace => ω t)
    ℙ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => volume.restrict (Ioo (0 : ℝ) 1)) t

/-- Draw `i` is determined by the draws before step `t` when `i < t`. -/
private lemma measurable_draw_of_lt {i t : ℕ} (h : i < t) :
    Measurable[MeasurableSpace.comap
      (fun (ω : SampleSpace) (j : Finset.range t) => ω j) MeasurableSpace.pi]
      fun ω : SampleSpace => ω i :=
  (measurable_pi_apply (⟨i, Finset.mem_range.mpr h⟩ : Finset.range t)).comp
    (comap_measurable fun (ω : SampleSpace) (j : Finset.range t) => ω j)

/-- Expectations over draw `t` are integrals over `(0, 1)`. -/
private lemma integral_draw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ)
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    ∫ ω : SampleSpace, f (ω t) ∂ℙ = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [← (measurePreserving_draw t).map_eq]
  exact (integral_map (measurePreserving_draw t).aemeasurable hf.aestronglyMeasurable).symm

/-- The information in the draws before step `t`. -/
def pastDraws : Filtration ℕ (inferInstance : MeasurableSpace SampleSpace) where
  seq t := MeasurableSpace.comap (fun (ω : SampleSpace) (j : Finset.range t) => ω j)
    MeasurableSpace.pi
  mono' _ _ hst := measurable_iff_comap_le.mp (@measurable_pi_lambda _ _ _ (_) _ _
    fun j => measurable_draw_of_lt ((Finset.mem_range.mp j.2).trans_le hst))
  le' _ := Measurable.comap_le (measurable_pi_lambda _ fun i =>
    (measurePreserving_draw i).measurable)

/-- The gradient of `L` plus an independent copy of `heavyNoise` in each minibatch. -/
noncomputable def heavyGradient (L : W ι → ℝ) (e : W ι) (t : ℕ) (ω : SampleSpace) :
    W ι → W ι :=
  noisyGradient L (heavyNoise e (ω t))

omit [Fintype ι] in
/-- `heavyNoise` is measurable. -/
private lemma measurable_heavyNoise [Finite ι] (e : W ι) : Measurable (heavyNoise e) := by
  haveI := Fintype.ofFinite ι
  unfold heavyNoise
  fun_prop

/-- `heavyNoise` has a finite `p`-th moment for $1 \le p < 2$. -/
theorem memLp_heavyNoise (e : W ι) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    MemLp (heavyNoise e) (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hp0 : 0 < p := by linarith
  have h_meas : Measurable fun x : ℝ => x ^ (-(1 / 2) : ℝ) := by fun_prop
  have h_pow : MemLp (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (ENNReal.ofReal p)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [← integrable_norm_rpow_iff h_meas.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    refine Integrable.congr ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
      (by linarith : -1 < -(1 / 2) * p)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
  have h_const : MemLp (fun _ : ℝ => (2 : ℝ)) (ENNReal.ofReal p)
      (volume.restrict (Ioo (0 : ℝ) 1)) := memLp_const 2
  refine (h_pow.sub h_const).of_le_mul (c := ‖e‖)
    (measurable_heavyNoise e).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [heavyNoise, norm_smul, mul_comm]
  rfl

/-- The draws before step `t` are independent of draw `t`. -/
private lemma indep_draw_past (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : SampleSpace => ω t) inferInstance) (pastDraws t)
      (ℙ : Measure SampleSpace) := by
  have h_all : iIndepFun (fun (i : ℕ) (ω : SampleSpace) => ω i) (ℙ : Measure SampleSpace) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => volume.restrict (Ioo (0 : ℝ) 1))
      (X := fun _ x => x) fun _ => measurable_id
  have h_pair := h_all.indepFun_finset {t} (Finset.range t)
    (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self)
    fun i => (measurePreserving_draw i).measurable
  exact (h_pair.comp (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ :
    ({t} : Finset ℕ))) measurable_id)

variable (L : SmoothObjective ι) (e w0 : W ι) (η ρ : ℕ → ℝ) (π : ι → Λ) (Qp : ℝ)

/-- The iterates depend only on the past draws. -/
private lemma stronglyMeasurable_iterate (t : ℕ) : StronglyMeasurable[pastDraws t]
    (zsharpMinibatchSequence (heavyGradient L.toFun e) w0 η ρ π Qp t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have h_prev := (ih.mono (pastDraws.mono t.le_succ)).measurable
    have h_draw : Measurable[pastDraws (t + 1)] fun ω : SampleSpace => ω t :=
      measurable_draw_of_lt t.lt_succ_self
    have h_noise := (measurable_heavyNoise e).comp h_draw
    have h_grad := L.lipschitz.continuous.measurable
    have h_ascent := (measurable_zsharpAscent π (ρ t) Qp).comp
      ((h_grad.comp h_prev).add h_noise)
    exact (h_prev.sub (((h_grad.comp (h_prev.add h_ascent)).add h_noise).const_smul
      (η t))).stronglyMeasurable

/-- **Heavy Noise Meets the Assumptions**: `heavyGradient` satisfies `MomentOracle` for every
$1 \le p < 2$. -/
theorem heavyGradient_momentOracle {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    MomentOracle L (heavyGradient L.toFun e)
      (zsharpMinibatchSequence (heavyGradient L.toFun e) w0 η ρ π Qp) pastDraws p
      (∫ x in Ioo (0 : ℝ) 1, ‖heavyNoise e x‖ ^ p) := by
  have h_noise (t : ℕ) : minibatchNoise L.toFun (heavyGradient L.toFun e)
      (zsharpMinibatchSequence (heavyGradient L.toFun e) w0 η ρ π Qp) t =
        fun ω => heavyNoise e (ω t) := by
    funext ω
    exact add_sub_cancel_left _ _
  refine ⟨fun t ω => ?_, stronglyMeasurable_iterate L e w0 η ρ π Qp, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [heavyGradient, noisyGradient, noisyGradient, dist_add_right]
    exact L.lipschitz.dist_le_mul x y
  · rw [h_noise]
    exact (memLp_heavyNoise e hp1 hp2).comp_measurePreserving (measurePreserving_draw t)
  · rw [h_noise]
    refine (condExp_indep_eq (measurePreserving_draw t).measurable.comap_le (pastDraws.le t)
      ((measurable_heavyNoise e).comp (comap_measurable _)).stronglyMeasurable
      (indep_draw_past t)).trans (Filter.Eventually.of_forall fun ω => ?_)
    exact (integral_draw t (measurable_heavyNoise e).stronglyMeasurable).trans
      (integral_heavyNoise e)
  · rw [h_noise]
    exact (integral_draw t ((measurable_heavyNoise e).norm.pow_const p).stronglyMeasurable).le

/-- **Heavy Noise Meets the Nonconvex Assumptions**: `heavyGradient` satisfies
`ConditionalMomentOracle`, so `moment_nonconvex_rate` applies to it. -/
theorem heavyGradient_conditionalMomentOracle {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ConditionalMomentOracle L (heavyGradient L.toFun e)
      (zsharpMinibatchSequence (heavyGradient L.toFun e) w0 η ρ π Qp) pastDraws p
      (∫ x in Ioo (0 : ℝ) 1, ‖heavyNoise e x‖ ^ p) := by
  have h_noise (t : ℕ) : minibatchNoise L.toFun (heavyGradient L.toFun e)
      (zsharpMinibatchSequence (heavyGradient L.toFun e) w0 η ρ π Qp) t =
        fun ω => heavyNoise e (ω t) := by
    funext ω
    exact add_sub_cancel_left _ _
  have h_meas := (measurable_heavyNoise e).norm.pow_const p
  refine ⟨heavyGradient_momentOracle L e w0 η ρ π Qp hp1 hp2, fun t => ?_, fun t => ?_⟩
  · rw [h_noise]
    exact ((measurable_heavyNoise e).comp
      (measurable_draw_of_lt t.lt_succ_self)).stronglyMeasurable
  · rw [h_noise]
    refine (condExp_indep_eq (measurePreserving_draw t).measurable.comap_le (pastDraws.le t)
      (h_meas.comp (comap_measurable _)).stronglyMeasurable (indep_draw_past t)).le.trans
      (Filter.Eventually.of_forall fun ω => ?_)
    exact (integral_draw t h_meas.stronglyMeasurable).le

/-- **Convergence Under Infinite Variance**: with independent `heavyNoise` in every
minibatch, the expected squared distance to the optimum is infinite after one step, while
$E\|w_T - w^*\|^p$ is at most a constant over $(T + \gamma)^{p-1}$ for every `T`. -/
theorem heavyGradient_converges (L : StronglyConvexObjective ι) {e : W ι} (he : e ≠ 0)
    (w0 w_star : W ι) (π : ι → Λ) (Qp : ℝ) {p γ ρ₀ : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (h_crit : gradient L.toFun w_star = 0) (hρ : 0 ≤ ρ₀) (hγ : 4 ≤ γ)
    (h_tight : 4 * (L.smoothness : ℝ) ^ 2 ≤ γ * L.μ ^ 2) :
    let w := zsharpMinibatchSequence (heavyGradient L.toFun e) w0
      (fun t => 4 / (L.μ * (t + γ))) (fun t => ρ₀ / (t + γ) ^ ((p - 1) / p)) π Qp
    ∫⁻ ω, ENNReal.ofReal (‖w 1 ω - w_star‖ ^ 2) ∂ℙ = ⊤ ∧
      ∃ C, ∀ T : ℕ, 𝔼[fun ω => ‖w T ω - w_star‖ ^ p] ≤ C / (T + γ) ^ (p - 1) := by
  intro w
  have hμ : 0 < L.μ := L.strongly_convex.1
  have hγ0 : 0 < γ := by linarith
  refine ⟨?_, _, moment_strongly_convex_decaying_radius
    (heavyGradient_momentOracle L.toSmoothObjective e w0 _ _ π Qp hp1 hp2) h_crit hp1 hp2.le
    hρ (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p) hγ h_tight⟩
  refine second_moment_step_eq_top L.toSmoothObjective
    (fun ω : SampleSpace => heavyNoise e (ω 0)) w0 w_star π Qp (by positivity)
    (by positivity) ?_
  have h_meas : Measurable fun x : ℝ => ENNReal.ofReal (‖heavyNoise e x‖ ^ 2) :=
    ((measurable_heavyNoise e).norm.pow_const 2).ennreal_ofReal
  rw [← second_moment_heavyNoise he]
  exact (measurePreserving_draw 0).lintegral_comp h_meas

end LeanSharp
