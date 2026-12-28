/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.MomentContraction

/-!
# Strongly Convex Rates Under Infinite Variance

This module iterates `minibatch_expected_contraction_rpow` into rates for
$E\|w_T - w^*\|^p$ with $1 \le p \le 2$. The algorithm is unmodified ZSharp, without
clipping. The rate $T^{-(p-1)}$ is slower for heavier tails and gives no decay at $p = 1$.

For plain SGD this rate is known: see arXiv:2508.04860, and Theorem 3.2 of arXiv:2606.00520 for
smooth losses without bounded gradients. New here are the ascent step and the floor in `ρ`.

## Main theorems

* `moment_strongly_convex_constant`: geometric convergence at a constant learning rate, to a
  neighbourhood set by the noise and the radius.
* `moment_strongly_convex_rate`: the rate $T^{-(p-1)}$ down to a floor set by the radius.
* `moment_strongly_convex_fixed_radius`: the floor $(2K\rho/\mu)^p$ for a constant radius.
* `moment_strongly_convex_decaying_radius`: no floor when the radius decays.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : StronglyConvexObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 w_star : W ι}
variable {π : ι → Λ} {Qp p M : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Constant-Rate Convergence in a Weaker Moment**: $E\|w_T - w^*\|^p$ decays
geometrically to $(2K\rho/\mu)^p + 24\eta^{p-1}M/\mu$. -/
theorem moment_strongly_convex_constant {η ρ : ℝ}
    (h : MomentOracle L.toSmoothObjective G
      (zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp) ℱ p M)
    (h_crit : gradient L.toFun w_star = 0) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (h_tight : η * (L.smoothness : ℝ) ^ 2 ≤ L.μ)
    (h_rate : η * L.μ ≤ 1) (T : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp T ω -
        w_star‖ ^ p] ≤
      (1 - η * L.μ / 2) ^ T * ‖w0 - w_star‖ ^ p +
        ((2 * (L.smoothness : ℝ) * ρ / L.μ) ^ p + 24 * η ^ (p - 1) * M / L.μ) := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  induction T with
  | zero =>
    simp only [zsharpMinibatchSequence, integral_const, probReal_univ, one_smul, pow_zero,
      one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ T ih =>
    have h_step := minibatch_expected_contraction_rpow h h_crit hp1 hp2 (fun _ => hη)
      (fun _ => hρ) (fun _ => h_tight) (fun _ => h_rate) T
    have h_mul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - η * L.μ / 2)
    have h_noise : η * L.μ / 2 * (24 * η ^ (p - 1) * M / L.μ) = 12 * η ^ p * M := by
      rw [← rpow_sub_one_mul_self hη.le hp1]
      field_simp
      ring
    rw [pow_succ]
    linarith

/-- The scalar step of the rate: $(1 - 1/s) / s^r \le 1 / (s + 1)^r$ for $r \le 1$. -/
private lemma rate_scalar_step {s r : ℝ} (hs : 1 ≤ s) (hr1 : r ≤ 1) :
    (1 - 1 / s) / s ^ r ≤ 1 / (s + 1) ^ r := by
  have hs0 : 0 < s := by linarith
  have h_ratio : (1 + 1 / s) ^ r ≤ 1 + 1 / s := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + 1 / s) hr1
    rwa [Real.rpow_one] at h
  have h_split : (s + 1) ^ r = s ^ r * (1 + 1 / s) ^ r := by
    rw [← Real.mul_rpow hs0.le (by positivity), mul_add, mul_one, mul_one_div_cancel hs0.ne']
  have h_pos : 0 < s ^ r := Real.rpow_pos_of_pos hs0 r
  rw [div_le_div_iff₀ h_pos (Real.rpow_pos_of_pos (by linarith) r), h_split, one_mul]
  have h_nonneg : 0 ≤ 1 - 1 / s := sub_nonneg.mpr ((div_le_one hs0).mpr hs)
  have h_mul := mul_le_mul_of_nonneg_left h_ratio h_nonneg
  have h_unit : (1 - 1 / s) * (1 + 1 / s) ≤ 1 := by linarith [sq_nonneg (1 / s)]
  linarith [mul_le_mul_of_nonneg_left (h_mul.trans h_unit) h_pos.le]

/-- **Rate Under Infinite Variance**: with $\eta_t = 4/(\mu(t + \gamma))$ and
$\gamma \ge \max(4, 4K^2/\mu^2)$, if $(2K\rho_t/\mu)^p \le F + R/(t + \gamma)^{p-1}$ then
$E\|w_T - w^*\|^p$ is within
$(\gamma^{p-1}\|w_0 - w^*\|^p + 12(4/\mu)^p M + 2R)/(T + \gamma)^{p-1}$ of `F`. -/
theorem moment_strongly_convex_rate {γ F R : ℝ} {ρ : ℕ → ℝ}
    (h : MomentOracle L.toSmoothObjective G (zsharpMinibatchSequence G w0
      (fun t => 4 / (L.μ * (t + γ))) ρ π Qp) ℱ p M)
    (h_crit : gradient L.toFun w_star = 0) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hρ : ∀ t, 0 ≤ ρ t)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hR : 0 ≤ R) (hγ : 4 ≤ γ)
    (h_tight : 4 * (L.smoothness : ℝ) ^ 2 ≤ γ * L.μ ^ 2)
    (h_radius : ∀ t : ℕ, (2 * (L.smoothness : ℝ) * ρ t / L.μ) ^ p ≤
      F + R / (t + γ) ^ (p - 1)) (T : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 (fun t => 4 / (L.μ * (t + γ))) ρ π Qp T ω -
        w_star‖ ^ p] ≤
      (γ ^ (p - 1) * ‖w0 - w_star‖ ^ p + 12 * (4 / L.μ) ^ p * M + 2 * R) /
        (T + γ) ^ (p - 1) + F := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have hγ0 : 0 < γ := by linarith
  have h_pos (t : ℕ) : 4 ≤ (t : ℝ) + γ := by linarith [t.cast_nonneg (α := ℝ)]
  have h_small (t : ℕ) : 4 / (L.μ * (t + γ)) * (L.smoothness : ℝ) ^ 2 ≤ L.μ := by
    have h_s := h_pos t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h_grow : γ * L.μ ^ 2 ≤ (t + γ) * L.μ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left t.cast_nonneg) (sq_nonneg _)
    linarith
  have h_unit (t : ℕ) : 4 / (L.μ * (t + γ)) * L.μ ≤ 1 := by
    have h_s := h_pos t
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h_s hμ.le]
  set N := 12 * (4 / L.μ) ^ p * M with hN
  have hN0 : 0 ≤ N := by positivity
  have h_start : 0 ≤ γ ^ (p - 1) * ‖w0 - w_star‖ ^ p := by positivity
  set C := γ ^ (p - 1) * ‖w0 - w_star‖ ^ p + N + 2 * R with hC
  induction T with
  | zero =>
    simp only [zsharpMinibatchSequence, integral_const, probReal_univ, one_smul,
      Nat.cast_zero, zero_add]
    have h_le : ‖w0 - w_star‖ ^ p ≤ C / γ ^ (p - 1) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hγ0 _)]
      linarith
    linarith
  | succ T ih =>
    have h_s := h_pos T
    have h_step := minibatch_expected_contraction_rpow h h_crit hp1 hp2
      (fun t => by have := h_pos t; positivity) hρ h_small h_unit T
    have h_rad := h_radius T
    set s : ℝ := (T : ℝ) + γ with hs
    have hs0 : 0 < s := by linarith
    have h_rate : 4 / (L.μ * s) * L.μ / 2 = 2 / s := by
      field_simp
      norm_num
    have h_var : 12 * (4 / (L.μ * s)) ^ p * M = N / s / s ^ (p - 1) := by
      rw [← div_div, Real.div_rpow (by positivity) hs0.le,
        ← rpow_sub_one_mul_self hs0.le hp1, hN]
      field_simp
    rw [h_rate, h_var] at h_step
    have h_mul := mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr ((div_le_one hs0).mpr (by linarith)) : 0 ≤ 1 - 2 / s)
    have h_floor := mul_le_mul_of_nonneg_left h_rad (by positivity : 0 ≤ 2 / s)
    have h_scalar := mul_le_mul_of_nonneg_left
      (rate_scalar_step (by linarith : 1 ≤ s) (by linarith : p - 1 ≤ 1))
      (by linarith : 0 ≤ C)
    have h_sum : (1 - 2 / s) * (C / s ^ (p - 1)) + 2 / s * (R / s ^ (p - 1)) +
        N / s / s ^ (p - 1) ≤ C * ((1 - 1 / s) / s ^ (p - 1)) := by
      have h_extra : 0 ≤ (C - (N + 2 * R)) / s / s ^ (p - 1) := by
        have : 0 ≤ C - (N + 2 * R) := by linarith
        positivity
      have h_eq : C * ((1 - 1 / s) / s ^ (p - 1)) - ((1 - 2 / s) * (C / s ^ (p - 1)) +
          2 / s * (R / s ^ (p - 1)) + N / s / s ^ (p - 1)) =
          (C - (N + 2 * R)) / s / s ^ (p - 1) := by
        ring
      linarith
    rw [Nat.cast_succ, show (T : ℝ) + 1 + γ = s + 1 by rw [hs]; ring]
    rw [mul_one_div] at h_scalar
    linarith

/-- **Constant Radius**: the floor of `moment_strongly_convex_rate` is $(2K\rho/\mu)^p$. -/
theorem moment_strongly_convex_fixed_radius {γ ρ : ℝ}
    (h : MomentOracle L.toSmoothObjective G (zsharpMinibatchSequence G w0
      (fun t => 4 / (L.μ * (t + γ))) (fun _ => ρ) π Qp) ℱ p M)
    (h_crit : gradient L.toFun w_star = 0) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hρ : 0 ≤ ρ)
    (hM : 0 ≤ M) (hγ : 4 ≤ γ) (h_tight : 4 * (L.smoothness : ℝ) ^ 2 ≤ γ * L.μ ^ 2)
    (T : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 (fun t => 4 / (L.μ * (t + γ))) (fun _ => ρ)
        π Qp T ω - w_star‖ ^ p] ≤
      (γ ^ (p - 1) * ‖w0 - w_star‖ ^ p + 12 * (4 / L.μ) ^ p * M) / (T + γ) ^ (p - 1) +
        (2 * (L.smoothness : ℝ) * ρ / L.μ) ^ p := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have h_main := moment_strongly_convex_rate h h_crit hp1 hp2 (fun _ => hρ) hM
    (F := (2 * (L.smoothness : ℝ) * ρ / L.μ) ^ p) (by positivity) le_rfl hγ h_tight
    (fun t => by rw [zero_div, add_zero]) T
  rwa [mul_zero, add_zero] at h_main

/-- **Decaying Radius**: with $\rho_t = \rho_0 (t + \gamma)^{-(p-1)/p}$ and $p > 1$ the floor
disappears, and $E\|w_T - w^*\|^p$ tends to zero at the rate $T^{-(p-1)}$. -/
theorem moment_strongly_convex_decaying_radius {γ ρ₀ : ℝ}
    (h : MomentOracle L.toSmoothObjective G (zsharpMinibatchSequence G w0
      (fun t => 4 / (L.μ * (t + γ))) (fun t => ρ₀ / (t + γ) ^ ((p - 1) / p)) π Qp) ℱ p M)
    (h_crit : gradient L.toFun w_star = 0) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hρ : 0 ≤ ρ₀)
    (hM : 0 ≤ M) (hγ : 4 ≤ γ) (h_tight : 4 * (L.smoothness : ℝ) ^ 2 ≤ γ * L.μ ^ 2)
    (T : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 (fun t => 4 / (L.μ * (t + γ)))
        (fun t => ρ₀ / (t + γ) ^ ((p - 1) / p)) π Qp T ω - w_star‖ ^ p] ≤
      (γ ^ (p - 1) * ‖w0 - w_star‖ ^ p + 12 * (4 / L.μ) ^ p * M +
        2 * (2 * (L.smoothness : ℝ) * ρ₀ / L.μ) ^ p) / (T + γ) ^ (p - 1) := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have h_s (t : ℕ) : 0 < (t : ℝ) + γ := by positivity
  have h_main := moment_strongly_convex_rate h h_crit hp1 hp2
    (fun t => div_nonneg hρ (Real.rpow_nonneg (h_s t).le _)) hM le_rfl
    (R := (2 * (L.smoothness : ℝ) * ρ₀ / L.μ) ^ p) (by positivity) hγ h_tight
    (fun t => ?_) T
  · rwa [add_zero] at h_main
  · have h_pow : (((t : ℝ) + γ) ^ ((p - 1) / p)) ^ p = (t + γ) ^ (p - 1) := by
      rw [← Real.rpow_mul (h_s t).le, div_mul_cancel₀ _ (by linarith)]
    rw [zero_add, ← h_pow, ← Real.div_rpow (by positivity) (Real.rpow_nonneg (h_s t).le _)]
    refine le_of_eq ?_
    congr 1
    ring

end LeanSharp
