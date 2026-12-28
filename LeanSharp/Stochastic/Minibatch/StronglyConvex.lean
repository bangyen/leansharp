/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Contraction

/-!
# Strongly Convex Rates of Minibatch ZSharp

This module iterates `minibatch_expected_contraction` into rates for the expected squared
distance to the optimum on smooth strongly convex losses.

## Main theorems

* `minibatch_strongly_convex_constant`: geometric convergence at a constant rate, to a
  neighbourhood set by the noise and the radius.
* `minibatch_strongly_convex_rate`: the $O(1/T)$ rate down to the perturbation floor.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : StronglyConvexObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 w_star : W ι}
variable {π : ι → Λ} {Qp σsq : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Constant-Rate Convergence**: at a constant learning rate the expected squared
distance decays geometrically to a neighbourhood of squared radius
$2\eta\sigma^2/\mu$ plus the perturbation floor. -/
theorem minibatch_strongly_convex_constant {η ρ : ℝ}
    (h : MinibatchOracle L.toSmoothObjective G
      (zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp) ℱ σsq)
    (h_crit : gradient L.toFun w_star = 0) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σsq)
    (h_tight : η * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4) (h_rate : η * L.μ ≤ 1) (T : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp T ω -
        w_star‖ ^ 2] ≤
      (1 - η * L.μ) ^ T * ‖w0 - w_star‖ ^ 2 +
        (zsharpErrorFloor L.smoothness L.μ ρ + 2 * η * σsq / L.μ) := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  induction T with
  | zero =>
    simp only [zsharpMinibatchSequence, integral_const, probReal_univ, one_smul, pow_zero,
      one_mul]
    exact le_add_of_nonneg_right (by unfold zsharpErrorFloor; positivity)
  | succ T ih =>
    have h_step := minibatch_expected_contraction h h_crit (fun _ => hη) (fun _ => hρ)
      (fun _ => h_tight) T
    have h_mul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h_rate)
    have h_noise : η * L.μ * (2 * η * σsq / L.μ) = 2 * η ^ 2 * σsq := by
      field_simp
    rw [pow_succ]
    linarith

/-- **Strongly Convex $O(1/T)$ Rate**: with $\eta_t = 2/(\mu(t + \gamma))$ and
$\gamma \ge 8K^2/\mu^2$, the expected squared distance is within
$(\gamma\|w_0 - w^*\|^2 + 8\sigma^2/\mu^2)/(T + \gamma)$ of the perturbation floor. -/
theorem minibatch_strongly_convex_rate {γ ρ : ℝ}
    (h : MinibatchOracle L.toSmoothObjective G (zsharpMinibatchSequence G w0
      (fun t => 2 / (L.μ * (t + γ))) (fun _ => ρ) π Qp) ℱ σsq)
    (h_crit : gradient L.toFun w_star = 0) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σsq) (hγ : 2 ≤ γ)
    (h_tight : 8 * (L.smoothness : ℝ) ^ 2 ≤ γ * L.μ ^ 2) (T : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence G w0 (fun t => 2 / (L.μ * (t + γ))) (fun _ => ρ)
        π Qp T ω - w_star‖ ^ 2] ≤
      (γ * ‖w0 - w_star‖ ^ 2 + 8 * σsq / L.μ ^ 2) / (T + γ) +
        zsharpErrorFloor L.smoothness L.μ ρ := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have h_floor : 0 ≤ zsharpErrorFloor L.smoothness L.μ ρ := by
    unfold zsharpErrorFloor
    positivity
  have h_pos (t : ℕ) : 2 ≤ (t : ℝ) + γ := by linarith [t.cast_nonneg (α := ℝ)]
  have h_small (t : ℕ) : 2 / (L.μ * (t + γ)) * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4 := by
    have h_s := h_pos t
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_four]
    have h_grow : γ * L.μ ^ 2 ≤ (t + γ) * L.μ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left t.cast_nonneg) (sq_nonneg _)
    linarith
  set C := γ * ‖w0 - w_star‖ ^ 2 + 8 * σsq / L.μ ^ 2 with hC
  have h_noise : 0 ≤ 8 * σsq / L.μ ^ 2 := by positivity
  have h_start : 0 ≤ γ * ‖w0 - w_star‖ ^ 2 := by positivity
  induction T with
  | zero =>
    simp only [zsharpMinibatchSequence, integral_const, probReal_univ, one_smul,
      Nat.cast_zero, zero_add]
    have h_le : ‖w0 - w_star‖ ^ 2 ≤ C / γ := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  | succ T ih =>
    have h_s := h_pos T
    have h_step := minibatch_expected_contraction h h_crit
      (fun t => by have := h_pos t; positivity) (fun _ => hρ) h_small T
    set s : ℝ := (T : ℝ) + γ with hs
    have h_rate : 2 / (L.μ * s) * L.μ = 2 / s := by field_simp
    have h_var : 2 * (2 / (L.μ * s)) ^ 2 * σsq = 8 * σsq / L.μ ^ 2 / s ^ 2 := by
      field_simp
      ring
    rw [h_rate, h_var] at h_step
    have h_mul := mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr ((div_le_one (by linarith)).mpr h_s))
    have h_noise_le : 8 * σsq / L.μ ^ 2 / s ^ 2 ≤ C / s ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
    have h_harmonic : (1 - 2 / s) * (C / s) + C / s ^ 2 ≤ C / (s + 1) := by
      have h_eq : (1 - 2 / s) * (C / s) + C / s ^ 2 =
          C / (s + 1) - C / (s ^ 2 * (s + 1)) := by
        field_simp
        ring
      have h_nonneg : 0 ≤ C / (s ^ 2 * (s + 1)) := by positivity
      linarith
    rw [Nat.cast_succ, show (T : ℝ) + 1 + γ = s + 1 by rw [hs]; ring]
    linarith

end LeanSharp
