/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Step
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# One ZSharp Step in a Weaker Moment

With infinite noise variance the expected squared distance is infinite after one step
(`second_moment_step_eq_top`). This module bounds the distance to the power $p$ instead, for
$1 \le p \le 2$. The bound is pathwise: a contraction, a floor set by the radius, a term
linear in the noise and a multiple of its `p`-th power.

The power inequality is known with the better constant $2^{2-p}$ in place of `6` (Rodomanov and
Nesterov, 2020). The larger constant allows a short proof from Bernoulli's inequality.

## Main definitions

* `powerDirection`: the vector $\|a\|^{p-2} a$, the gradient of $\|a\|^p / p$.

## Main theorems

* `rpow_sub_one_mul_self`: $x^{p-1} x = x^p$ for $x \ge 0$.
* `norm_add_rpow_le`: $\|a + b\|^p \le \|a\|^p + p\langle \|a\|^{p-2} a, b\rangle + 6\|b\|^p$.
* `add_rpow_le_split`: $(x + y)^p \le (1 - \theta)^{1-p} x^p + \theta (y / \theta)^p$.
* `norm_gradient_step_le`: an exact gradient step contracts the distance to the optimum.
* `minibatch_step_distance_rpow`: the pathwise bound for one ZSharp step.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector $\|a\|^{p-2} a$. -/
noncomputable def powerDirection (p : ℝ) (a : E) : E := ‖a‖ ^ (p - 2) • a

/-- $x^{p-1} x = x^p$ for $x \ge 0$ and $p \ge 1$. -/
lemma rpow_sub_one_mul_self {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) : x ^ (p - 1) * x = x ^ p := by
  rcases hx.eq_or_lt with rfl | h
  · rw [mul_zero, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_add_one h.ne', sub_add_cancel]

/-- **Power Inequality**: a first-order expansion of $\|a + b\|^p$ whose remainder is of
order $\|b\|^p$, for $1 \le p \le 2$. -/
theorem norm_add_rpow_le (a b : E) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * inner ℝ (powerDirection p a) b + 6 * ‖b‖ ^ p := by
  have hB := norm_nonneg b
  have hBp : 0 ≤ ‖b‖ ^ p := Real.rpow_nonneg hB p
  rw [powerDirection, real_inner_smul_left]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_add, norm_zero, inner_zero_left, Real.zero_rpow (by linarith : p ≠ 0)]
    linarith
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h_cs := neg_le_of_abs_le (abs_real_inner_le_norm a b)
  have h_two : ‖a‖ ^ p = ‖a‖ ^ (p - 2) * ‖a‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hA]
    norm_num
  have h_weight : 0 ≤ ‖a‖ ^ (p - 2) := Real.rpow_nonneg hA.le _
  rcases le_or_gt ‖b‖ ‖a‖ with h_le | h_gt
  · set s := (2 * inner ℝ a b + ‖b‖ ^ 2) / ‖a‖ ^ 2 with hs
    have h_expand : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 * (1 + s) := by
      rw [norm_add_sq_real, hs]
      field_simp
      ring
    have h_s : 0 ≤ 1 + s := by
      by_contra h_neg
      have := mul_neg_of_pos_of_neg (pow_pos hA 2) (not_le.mp h_neg)
      linarith [sq_nonneg ‖a + b‖]
    have h_half (x : ℝ) (hx : 0 ≤ x) : x ^ p = (x ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1
      push_cast
      ring
    have h_bern := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ s)
      (by linarith : 0 ≤ p / 2) (by linarith : p / 2 ≤ 1)
    have h_rem : ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 ≤ ‖b‖ ^ p := by
      rcases hB.eq_or_lt with h | h
      · rw [← h, zero_pow two_ne_zero, mul_zero]
        exact Real.rpow_nonneg le_rfl p
      · have h_b : ‖b‖ ^ p = ‖b‖ ^ (p - 2) * ‖b‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add h]
          norm_num
        rw [h_b]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos h h_le (by linarith)) (sq_nonneg _)
    calc ‖a + b‖ ^ p = ‖a‖ ^ p * (1 + s) ^ (p / 2) := by
          rw [h_half _ (norm_nonneg _), h_expand, Real.mul_rpow (sq_nonneg _) h_s,
            ← h_half _ hA.le]
      _ ≤ ‖a‖ ^ p * (1 + p / 2 * s) :=
          mul_le_mul_of_nonneg_left h_bern (Real.rpow_nonneg hA.le p)
      _ = ‖a‖ ^ p + p * (‖a‖ ^ (p - 2) * inner ℝ a b) +
          p / 2 * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2) := by
          rw [h_two, hs]
          field_simp
          ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left h_rem (by linarith : 0 ≤ p / 2)
          have := mul_le_mul_of_nonneg_right (by linarith : p / 2 ≤ 1) hBp
          linarith
  · have h_big : ‖a + b‖ ^ p ≤ 4 * ‖b‖ ^ p := by
      calc ‖a + b‖ ^ p ≤ (2 * ‖b‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_add_le a b]) (by linarith)
        _ = 2 ^ p * ‖b‖ ^ p := Real.mul_rpow zero_le_two hB
        _ ≤ 2 ^ (2 : ℝ) * ‖b‖ ^ p := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two hp2) hBp
        _ = 4 * ‖b‖ ^ p := by norm_num
    have h_low : -‖b‖ ^ p ≤ ‖a‖ ^ (p - 2) * inner ℝ a b := by
      have h_one : ‖a‖ ^ (p - 2) * ‖a‖ = ‖a‖ ^ (p - 1) := by
        rw [← Real.rpow_add_one hA.ne']
        congr 1
        ring
      have h_mono : ‖a‖ ^ (p - 1) * ‖b‖ ≤ ‖b‖ ^ p := by
        rw [← rpow_sub_one_mul_self hB hp1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hA.le h_gt.le (by linarith)) hB
      have h_mul := mul_le_mul_of_nonneg_left h_cs h_weight
      rw [mul_neg, ← mul_assoc, h_one] at h_mul
      linarith
    have := mul_le_mul_of_nonneg_left h_low (by linarith : 0 ≤ p)
    have := mul_le_mul_of_nonneg_right hp2 hBp
    linarith [Real.rpow_nonneg hA.le p]

/-- **Convex Split** of a `p`-th power with weight `θ`. -/
lemma add_rpow_le_split {x y θ p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 ≤ p) : (x + y) ^ p ≤ (1 - θ) ^ (1 - p) * x ^ p + θ * (y / θ) ^ p := by
  have hq : 0 < 1 - θ := sub_pos.mpr hθ1
  have h := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (div_nonneg hx hq.le))
    (Set.mem_Ici.mpr (div_nonneg hy hθ.le)) hq.le hθ.le (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at h
  rw [mul_div_cancel₀ x hq.ne', mul_div_cancel₀ y hθ.ne', Real.div_rpow hx hq.le] at h
  rw [Real.rpow_sub hq, Real.rpow_one]
  refine h.trans (le_of_eq ?_)
  ring

/-- **Exact Step**: for $\eta K^2 \le \mu$ and $\eta\mu \le 1$, a step along the exact
gradient contracts the distance to a critical point by $1 - \eta\mu/2$. -/
lemma norm_gradient_step_le (L : StronglyConvexObjective ι) (w w_star : W ι) {η : ℝ}
    (h_crit : gradient L.toFun w_star = 0) (hη : 0 ≤ η)
    (h_tight : η * (L.smoothness : ℝ) ^ 2 ≤ L.μ) (h_rate : η * L.μ ≤ 1) :
    ‖w - w_star - η • gradient L.toFun w‖ ≤ (1 - η * L.μ / 2) * ‖w - w_star‖ := by
  have h_mono := gradient_strongly_monotone L.strongly_convex w_star w
  have h_lip := L.lipschitz.norm_sub_le w w_star
  rw [h_crit, sub_zero] at h_mono h_lip
  have h_grad := pow_le_pow_left₀ (norm_nonneg _) h_lip 2
  rw [mul_pow] at h_grad
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  have h_one := mul_le_mul_of_nonneg_left h_mono hη
  have h_two := mul_le_mul_of_nonneg_left h_grad (sq_nonneg η)
  have h_three := mul_le_mul_of_nonneg_right h_tight
    (mul_nonneg hη (sq_nonneg ‖w - w_star‖))
  have h_sq := mul_nonneg (sq_nonneg (η * L.μ)) (sq_nonneg ‖w - w_star‖)
  linarith

/-- **Pathwise Bound in a Weaker Moment**: with $\theta = \eta\mu/2$, the distance to the
power $p$ contracts by $1 - \theta$, up to $\theta (2K\rho/\mu)^p$, a term linear in the
noise `ξ` and $12\eta^p\|\xi\|^p$. -/
theorem minibatch_step_distance_rpow (L : StronglyConvexObjective ι) (G : W ι → W ι)
    (hG : LipschitzWith L.smoothness G) (w w_star : W ι) {η ρ p : ℝ} (π : ι → Λ) (Qp : ℝ)
    (h_crit : gradient L.toFun w_star = 0) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (h_tight : η * (L.smoothness : ℝ) ^ 2 ≤ L.μ) (h_rate : η * L.μ ≤ 1)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ‖zsharpMinibatchStep G w η ρ π Qp - w_star‖ ^ p ≤
      (1 - η * L.μ / 2) * ‖w - w_star‖ ^ p +
        η * L.μ / 2 * (2 * (L.smoothness : ℝ) * ρ / L.μ) ^ p +
        (-((1 - η * L.μ / 2) ^ (1 - p) * p * η) *
            inner ℝ (powerDirection p (w - w_star - η • gradient L.toFun w))
              (G w - gradient L.toFun w) +
          12 * η ^ p * ‖G w - gradient L.toFun w‖ ^ p) := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have hK : 0 ≤ (L.smoothness : ℝ) := L.smoothness.coe_nonneg
  set D := gradient L.toFun w
  set a := w - w_star - η • D
  set ξ := G w - D
  set ε := zsharpAscent (G w) π ρ Qp
  set θ := η * L.μ / 2 with hθ_def
  have hθ : 0 < θ := by positivity
  have hq : 1 / 2 ≤ 1 - θ := by linarith
  have h_err : ‖G (w + ε) - G w‖ ≤ (L.smoothness : ℝ) * ρ := by
    have h_lip := hG.norm_sub_le (w + ε) w
    rw [add_sub_cancel_left] at h_lip
    exact h_lip.trans (mul_le_mul_of_nonneg_left (norm_zsharpAscent_le _ π ρ Qp hρ) hK)
  have h_split : zsharpMinibatchStep G w η ρ π Qp - w_star =
      (a + -(η • ξ)) - η • (G (w + ε) - G w) := by
    change w - η • G (w + ε) - w_star = (w - w_star - η • D + -(η • (G w - D))) -
      η • (G (w + ε) - G w)
    rw [smul_sub, smul_sub]
    abel
  have h_norm : ‖zsharpMinibatchStep G w η ρ π Qp - w_star‖ ≤
      ‖a + -(η • ξ)‖ + η * ((L.smoothness : ℝ) * ρ) := by
    rw [h_split]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left h_err hη.le
  have h_pow := (Real.rpow_le_rpow (norm_nonneg _) h_norm (by linarith)).trans
    (add_rpow_le_split (norm_nonneg _) (by positivity) hθ (by linarith) hp1)
  have h_radius : η * ((L.smoothness : ℝ) * ρ) / θ = 2 * (L.smoothness : ℝ) * ρ / L.μ := by
    rw [hθ_def]
    field_simp
  rw [h_radius] at h_pow
  have h_noise := norm_add_rpow_le a (-(η • ξ)) hp1 hp2
  rw [inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hη.le,
    Real.mul_rpow hη.le (norm_nonneg _)] at h_noise
  set c := (1 - θ) ^ (1 - p) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by linarith) _
  have hc2 : c ≤ 2 := by
    calc c ≤ (1 / 2 : ℝ) ^ (1 - p) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by linarith)
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 2 := by norm_num [Real.rpow_neg_one]
  have h_main : c * ‖a‖ ^ p ≤ (1 - θ) * ‖w - w_star‖ ^ p := by
    have h_step := Real.rpow_le_rpow (norm_nonneg a)
      (norm_gradient_step_le L w w_star h_crit hη.le h_tight h_rate) (by linarith : 0 ≤ p)
    rw [Real.mul_rpow (by linarith) (norm_nonneg _)] at h_step
    refine (mul_le_mul_of_nonneg_left h_step hc0).trans (le_of_eq ?_)
    rw [← mul_assoc, hc, ← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
  have h_tail : 0 ≤ η ^ p * ‖ξ‖ ^ p := by positivity
  linarith [mul_le_mul_of_nonneg_left h_noise hc0, mul_le_mul_of_nonneg_right hc2 h_tail]

end LeanSharp
