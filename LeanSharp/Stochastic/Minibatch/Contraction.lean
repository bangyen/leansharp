/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Descent

/-!
# Strongly Convex Contraction of Minibatch ZSharp

This module derives the per-step contraction of the squared distance to the optimum for
the paper's stochastic update on smooth strongly convex losses. Its perturbation term is
the `zsharpErrorFloor` of the deterministic theory.

## Main theorems

* `minibatch_step_distance`: pathwise contraction, up to terms in the noise.
* `minibatch_expected_contraction`: the contraction in expectation.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- The scalar core of the distance bound. Here `d` is the distance to the optimum, `g` the
gradient norm, `x` and `y` the inner products of the noise with the displacement and the
gradient, and `s` the squared noise norm. -/
private lemma distance_scalar_bound {η μ K ρ d g x y s ip h : ℝ} (hη : 0 ≤ η) (hμ : 0 < μ)
    (hg0 : 0 ≤ g) (hg : g ≤ K * d) (h_tight : η * K ^ 2 ≤ μ / 4)
    (h_ip : μ * d ^ 2 + x - K * ρ * d ≤ ip)
    (h_sq : h ≤ 2 * (g ^ 2 + 2 * y + s) + 2 * (K * ρ) ^ 2) :
    d ^ 2 - 2 * η * ip + η ^ 2 * h ≤
      (1 - η * μ) * d ^ 2 + η * μ * zsharpErrorFloor K μ ρ +
        (4 * η ^ 2 * y - 2 * η * x + 2 * η ^ 2 * s) := by
  have h_floor : μ * zsharpErrorFloor K μ ρ = 2 * K ^ 2 * ρ ^ 2 / μ + μ / 2 * ρ ^ 2 := by
    unfold zsharpErrorFloor
    field_simp
  have h_young : 2 * (K * ρ) * d ≤ μ / 2 * d ^ 2 + 2 * K ^ 2 * ρ ^ 2 / μ := by
    have h_nonneg : 0 ≤ (μ * d - 2 * (K * ρ)) ^ 2 / (2 * μ) := by positivity
    have h_eq : (μ * d - 2 * (K * ρ)) ^ 2 / (2 * μ) =
        μ / 2 * d ^ 2 + 2 * K ^ 2 * ρ ^ 2 / μ - 2 * (K * ρ) * d := by
      field_simp
      ring
    linarith
  have h_grad : g ^ 2 ≤ K ^ 2 * d ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hg0 hg 2
  have h_curv := mul_le_mul_of_nonneg_right h_tight
    (by positivity : 0 ≤ 2 * d ^ 2 + 2 * ρ ^ 2)
  have h_quad : η * h ≤ μ / 4 * (2 * d ^ 2 + 2 * ρ ^ 2) + η * (4 * y + 2 * s) := by
    linarith [mul_le_mul_of_nonneg_left h_sq hη, mul_le_mul_of_nonneg_left h_grad hη]
  have h_rate : -(2 * ip) + η * h ≤ -(μ * d ^ 2) + μ * zsharpErrorFloor K μ ρ +
      (4 * η * y - 2 * x + 2 * η * s) := by
    rw [h_floor]
    linarith
  linarith [mul_le_mul_of_nonneg_left h_rate hη]

/-- **Pathwise Distance Contraction**: one step contracts the squared distance to a critical
point `w_star` by $1 - \eta\mu$, up to the perturbation floor, a term linear in the noise
`ξ` and $2\eta^2\|\xi\|^2$. -/
theorem minibatch_step_distance (L : StronglyConvexObjective ι) (G : W ι → W ι)
    (hG : LipschitzWith L.smoothness G) (w w_star : W ι) (η ρ : ℝ) (π : ι → Λ) (Qp : ℝ)
    (h_crit : gradient L.toFun w_star = 0) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (h_tight : η * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4) :
    ‖zsharpMinibatchStep G w η ρ π Qp - w_star‖ ^ 2 ≤
      (1 - η * L.μ) * ‖w - w_star‖ ^ 2 + η * L.μ * zsharpErrorFloor L.smoothness L.μ ρ +
        (inner ℝ ((4 * η ^ 2) • gradient L.toFun w - (2 * η) • (w - w_star))
            (G w - gradient L.toFun w) +
          2 * η ^ 2 * ‖G w - gradient L.toFun w‖ ^ 2) := by
  set D := gradient L.toFun w with hD
  set h := G (w + zsharpAscent (G w) π ρ Qp) with hh
  have h_err : ‖h - G w‖ ≤ (L.smoothness : ℝ) * ρ := by
    have h_lip := hG.norm_sub_le (w + zsharpAscent (G w) π ρ Qp) w
    rw [add_sub_cancel_left] at h_lip
    exact h_lip.trans (mul_le_mul_of_nonneg_left (norm_zsharpAscent_le _ π ρ Qp hρ)
      L.smoothness.coe_nonneg)
  have h_grad : ‖D‖ ≤ (L.smoothness : ℝ) * ‖w - w_star‖ := by
    have h_lip := L.lipschitz.norm_sub_le w w_star
    rwa [h_crit, sub_zero] at h_lip
  have h_ip : L.μ * ‖w - w_star‖ ^ 2 + inner ℝ (w - w_star) (G w - D) -
      (L.smoothness : ℝ) * ρ * ‖w - w_star‖ ≤ inner ℝ h (w - w_star) := by
    have h_mono := gradient_strongly_monotone L.strongly_convex w_star w
    rw [h_crit, sub_zero, ← hD, real_inner_comm] at h_mono
    have h_cs := neg_le_of_abs_le (abs_real_inner_le_norm (w - w_star) (h - G w))
    have h_mul := mul_le_mul_of_nonneg_left h_err (norm_nonneg (w - w_star))
    rw [inner_sub_right] at h_cs ⊢
    rw [real_inner_comm (w - w_star) h]
    linarith
  have h_sq : ‖h‖ ^ 2 ≤ 2 * (‖D‖ ^ 2 + 2 * inner ℝ D (G w - D) + ‖G w - D‖ ^ 2) +
      2 * ((L.smoothness : ℝ) * ρ) ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
    have h_tri := norm_add_le (G w) (h - G w)
    rw [add_sub_cancel] at h_tri
    have h_pow := pow_le_pow_left₀ (norm_nonneg h) (h_tri.trans (add_le_add_right h_err _)) 2
    linarith [sq_nonneg (‖G w‖ - (L.smoothness : ℝ) * ρ)]
  have h_scalar := distance_scalar_bound hη L.strongly_convex.1 (norm_nonneg D) h_grad
    h_tight h_ip h_sq
  rw [zsharpMinibatchStep, ← hh, norm_descent_step_sq w w_star h η, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left]
  linarith

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : StronglyConvexObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 w_star : W ι}
variable {π : ι → Λ} {Qp σsq : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- The two noise terms of the pathwise bound have expectation at most `2 * η ^ 2 * σsq`:
the linear one averages to zero because its coefficient is determined by the past. -/
private lemma noise_terms_le {w : ℕ → Ω → W ι}
    (h : MinibatchOracle L.toSmoothObjective G w ℱ σsq) {t : ℕ} (hw : MemLp (w t) 2 ℙ)
    (η : ℝ) :
    Integrable (fun ω => (inner ℝ ((4 * η ^ 2) • gradient L.toFun (w t ω) -
        (2 * η) • (w t ω - w_star)) (minibatchNoise L.toFun G w t ω) : ℝ) +
        2 * η ^ 2 * ‖minibatchNoise L.toFun G w t ω‖ ^ 2) ℙ ∧
      ∫ ω, ((inner ℝ ((4 * η ^ 2) • gradient L.toFun (w t ω) -
        (2 * η) • (w t ω - w_star)) (minibatchNoise L.toFun G w t ω) : ℝ) +
        2 * η ^ 2 * ‖minibatchNoise L.toFun G w t ω‖ ^ 2) ∂ℙ ≤ 2 * η ^ 2 * σsq := by
  have h_grad_mem : MemLp (fun ω => (4 * η ^ 2) • gradient L.toFun (w t ω)) 2 ℙ :=
    (memLp_gradient_comp L.toSmoothObjective hw).const_smul (4 * η ^ 2)
  have h_const : MemLp (fun _ : Ω => w_star) 2 ℙ := memLp_const w_star
  have h_disp_mem : MemLp (fun ω => (2 * η) • (w t ω - w_star)) 2 ℙ :=
    (hw.sub h_const).const_smul (2 * η)
  have h_grad_meas : StronglyMeasurable[ℱ t] fun ω => (4 * η ^ 2) • gradient L.toFun (w t ω) :=
    (L.lipschitz.continuous.comp_stronglyMeasurable (h.adapted t)).const_smul (4 * η ^ 2)
  have h_disp_meas : StronglyMeasurable[ℱ t] fun ω => (2 * η) • (w t ω - w_star) :=
    ((h.adapted t).sub stronglyMeasurable_const).const_smul (2 * η)
  have hv_mem := h_grad_mem.sub h_disp_mem
  have h_cross_int := integrable_inner_of_memLp hv_mem (h.noise_memLp t)
  have h_cross_cond := h.condExp_inner_noise (h_grad_meas.sub h_disp_meas) hv_mem
  have h_noise_int : Integrable
      (fun ω => 2 * η ^ 2 * ‖minibatchNoise L.toFun G w t ω‖ ^ 2) ℙ :=
    (h.noise_memLp t).norm.integrable_sq.const_mul _
  have h_cross := integral_condExp (μ := ℙ) (ℱ.le t) (f := fun ω =>
    (inner ℝ (((fun ω => (4 * η ^ 2) • gradient L.toFun (w t ω)) -
      fun ω => (2 * η) • (w t ω - w_star)) ω) (minibatchNoise L.toFun G w t ω) : ℝ))
  rw [integral_congr_ae h_cross_cond, Pi.zero_def, integral_zero] at h_cross
  have h_var : ∫ ω, ‖minibatchNoise L.toFun G w t ω‖ ^ 2 ∂ℙ ≤ σsq := by
    rw [← integral_condExp (ℱ.le t)]
    refine (integral_mono_ae integrable_condExp (integrable_const σsq)
      (h.noise_variance t)).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨h_cross_int.add h_noise_int, ?_⟩
  refine (integral_add h_cross_int h_noise_int).le.trans ?_
  rw [← h_cross, zero_add, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h_var (by positivity)

/-- **Expected Contraction**: for $0 \le \eta_t$ and $\eta_t K^2 \le \mu/4$, the expected
squared distance contracts by $1 - \eta_t\mu$ up to the floor and $2\eta_t^2\sigma^2$. -/
theorem minibatch_expected_contraction {η ρ : ℕ → ℝ}
    (h : MinibatchOracle L.toSmoothObjective G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (h_crit : gradient L.toFun w_star = 0) (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4) (t : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 η ρ π Qp (t + 1) ω - w_star‖ ^ 2] ≤
      (1 - η t * L.μ) * 𝔼[fun ω => ‖zsharpMinibatchSequence G w0 η ρ π Qp t ω - w_star‖ ^ 2] +
        η t * L.μ * zsharpErrorFloor L.smoothness L.μ (ρ t) + 2 * η t ^ 2 * σsq := by
  have hw := h.memLp_iterate hρ
  set w := zsharpMinibatchSequence G w0 η ρ π Qp
  have h_const : MemLp (fun _ : Ω => w_star) 2 ℙ := memLp_const w_star
  have h_dist (s : ℕ) : Integrable (fun ω => ‖w s ω - w_star‖ ^ 2) ℙ :=
    ((hw s).sub h_const).norm.integrable_sq
  have h_scaled : Integrable (fun ω => (1 - η t * L.μ) * ‖w t ω - w_star‖ ^ 2) ℙ :=
    (h_dist t).const_mul _
  have h_floor : Integrable (fun _ : Ω =>
      η t * L.μ * zsharpErrorFloor L.smoothness L.μ (ρ t)) ℙ := integrable_const _
  obtain ⟨h_noise_int, h_noise⟩ := noise_terms_le (w_star := w_star) h (hw t) (η t)
  have h_int := integral_mono (h_dist (t + 1)) ((h_scaled.add h_floor).add h_noise_int)
    fun ω => minibatch_step_distance L (G t ω) (h.sample_lipschitz t ω) (w t ω) w_star
      (η t) (ρ t) π Qp h_crit (hη t) (hρ t) (h_tight t)
  have h_split := integral_add (h_scaled.add h_floor) h_noise_int
  have h_split_main := integral_add h_scaled h_floor
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h_split_main
  refine (h_int.trans h_split.le).trans ?_
  exact add_le_add h_split_main.le h_noise

end LeanSharp
