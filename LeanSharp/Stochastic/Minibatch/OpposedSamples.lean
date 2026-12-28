/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Step
import LeanSharp.Theory.Dynamics.FloorNecessity

/-!
# Two Samples With Opposed Ascent Steps

This module studies two quadratic sample losses whose average is minimized at `0`. At `0`
their ascent steps point in opposite directions but meet different curvatures, so the
perturbation leaves a bias in the mean ZSharp update.

## Main definitions

* `sampleGradient`: the gradients of the two sample losses.

## Main theorems

* `sampleGradient_true`, `sampleGradient_false`: the fields are gradients of quadratics.
* `average_sampleGradient`: the average gradient is `2 • v`, so the optimum is `0`.
* `average_drift_ge`: the mean update has a bias of `ρ / √2` near the optimum.
-/

namespace LeanSharp

/-- The gradient of $\|v - d\|^2/2$ or of $3\|v + d/3\|^2/2$, with `d` the vector
`cycleDirection`. -/
noncomputable def sampleGradient : Bool → W (Fin 3) → W (Fin 3)
  | true, v => v - cycleDirection
  | false, v => (3 : ℝ) • v + cycleDirection

private lemma gradient_shifted_quadratic (k : ℝ) (p v : W (Fin 3)) :
    gradient (fun x => k / 2 * ‖x - p‖ ^ 2) v = k • (v - p) := by
  have h_deriv : HasFDerivAt (fun x : W (Fin 3) => k / 2 * ‖x - p‖ ^ 2)
      (innerSL ℝ (k • (v - p))) v := by
    have h := (((hasFDerivAt_id v).sub_const p).norm_sq).const_mul (k / 2)
    refine h.congr_fderiv ?_
    ext x
    change k / 2 * (2 • inner ℝ (v - p) x) = inner ℝ (k • (v - p)) x
    rw [inner_smul_left, two_nsmul]
    change k / 2 * (_ + _) = k * _
    ring
  unfold gradient
  rw [h_deriv.fderiv]
  exact (InnerProductSpace.toDual ℝ (W (Fin 3))).symm_apply_apply _

/-- The first field is the gradient of a quadratic with curvature one. -/
theorem sampleGradient_true :
    sampleGradient true = gradient fun x => 1 / 2 * ‖x - cycleDirection‖ ^ 2 := by
  funext v
  rw [gradient_shifted_quadratic, one_smul]
  rfl

/-- The second field is the gradient of a quadratic with curvature three. -/
theorem sampleGradient_false : sampleGradient false =
    gradient fun x => 3 / 2 * ‖x - (-(1 / 3) : ℝ) • cycleDirection‖ ^ 2 := by
  funext v
  rw [gradient_shifted_quadratic]
  change (3 : ℝ) • v + cycleDirection = _
  module

/-- The average gradient is `2 • v`, so the average loss is minimized at `0`. -/
theorem average_sampleGradient (v : W (Fin 3)) :
    (1 / 2 : ℝ) • (sampleGradient true v + sampleGradient false v) = (2 : ℝ) • v := by
  change (1 / 2 : ℝ) • (v - cycleDirection + ((3 : ℝ) • v + cycleDirection)) = _
  module

/-- On multiples of `cycleDirection` the ascent step is a signed multiple of it. -/
private lemma ascent_on_line (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s : ℝ, zsharpAscent (a • cycleDirection) (fun _ => ()) ρ (1 / 3) = s • cycleDirection ∧
      |s| ≤ ρ ∧ (0 < a → s = ρ / √2) ∧ (a < 0 → s = -(ρ / √2)) := by
  have h_norm : ‖cycleDirection‖ = √2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1
    change ‖(1 : ℝ)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 2
    norm_num
  have h_sqrt : 0 < √(2 : ℝ) := by positivity
  have h_le : ρ / √2 ≤ ρ :=
    div_le_self hρ.le (Real.one_le_sqrt.mpr one_le_two)
  have h_nonneg : 0 ≤ ρ / √2 := by positivity
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨0, ?_, ?_, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
    · have h_filtered : ‖percentileFilteredGradient ((0 : ℝ) • cycleDirection)
          (fun _ => ()) (1 / 3)‖ = 0 := by
        refine le_antisymm ((norm_percentile_filtered_gradient_le _ _ _).trans ?_)
          (norm_nonneg _)
        rw [zero_smul, norm_zero]
      rw [zero_smul] at h_filtered ⊢
      simp only [zsharpAscent, h_filtered, if_true, norm_zero]
    · rw [abs_zero]
      exact hρ.le
  · have h_ne : ‖a • cycleDirection‖ ≠ 0 := by
      rw [norm_smul, h_norm]
      exact mul_ne_zero (norm_ne_zero_iff.mpr ha) h_sqrt.ne'
    have h_ascent : zsharpAscent (a • cycleDirection) (fun _ => ()) ρ (1 / 3) =
        (ρ / ‖a • cycleDirection‖ * a) • cycleDirection := by
      simp only [zsharpAscent, filtered_cycleDirection ha, if_neg h_ne, smul_smul]
    rw [norm_smul, h_norm, Real.norm_eq_abs] at h_ascent
    refine ⟨_, h_ascent, ?_, fun h => ?_, fun h => ?_⟩
    · have h_abs : 0 < |a| := abs_pos.mpr ha
      rw [abs_mul, abs_div, abs_mul, abs_abs, abs_of_pos hρ, abs_of_pos h_sqrt]
      refine (le_of_eq ?_).trans h_le
      field_simp
    · rw [abs_of_pos h]
      field_simp
    · rw [abs_of_neg h]
      field_simp

/-- **Biased Mean Update**: on the line through `cycleDirection` both samples stay on the
line, and the mean of the two new coordinates is `c - η * D` with a drift `D` that exceeds
`2 * c + ρ / √2` minus a quadratic term. At the optimum `c = 0` the drift is positive. -/
theorem average_drift_ge (c : ℝ) {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ) :
    ∃ c₁ c₂ : ℝ,
      zsharpMinibatchStep (sampleGradient true) (c • cycleDirection) η ρ (fun _ => ())
        (1 / 3) = c₁ • cycleDirection ∧
      zsharpMinibatchStep (sampleGradient false) (c • cycleDirection) η ρ (fun _ => ())
        (1 / 3) = c₂ • cycleDirection ∧
      (c₁ + c₂) / 2 ≤ c - η * (2 * c + ρ / √2 - 27 * ρ * c ^ 2) := by
  have h_first : sampleGradient true (c • cycleDirection) = (c - 1) • cycleDirection := by
    change c • cycleDirection - cycleDirection = _
    module
  have h_second : sampleGradient false (c • cycleDirection) =
      (3 * c + 1) • cycleDirection := by
    change (3 : ℝ) • c • cycleDirection + cycleDirection = _
    module
  obtain ⟨s, hs, hs_abs, -, hs_neg⟩ := ascent_on_line (c - 1) hρ
  obtain ⟨r, hr, hr_abs, hr_pos, -⟩ := ascent_on_line (3 * c + 1) hρ
  refine ⟨c - η * (c + s - 1), c - η * (3 * (c + r) + 1), ?_, ?_, ?_⟩
  · rw [zsharpMinibatchStep, h_first, hs]
    change _ - η • (c • cycleDirection + s • cycleDirection - cycleDirection) = _
    module
  · rw [zsharpMinibatchStep, h_second, hr]
    change _ - η • ((3 : ℝ) • (c • cycleDirection + r • cycleDirection) + cycleDirection) = _
    module
  have h_drift : ρ / √2 - 27 * ρ * c ^ 2 ≤ (s + 3 * r) / 2 := by
    by_cases h : -(1 / 3) < c ∧ c < 1 / 3
    · rw [hs_neg (by linarith [h.2]), hr_pos (by linarith [h.1])]
      linarith [mul_nonneg hρ.le (sq_nonneg c)]
    · have h_far : 1 / 9 ≤ c ^ 2 := by
        have h_abs : 1 / 3 ≤ |c| := by
          by_contra h_lt
          exact h (abs_lt.mp (not_le.mp h_lt))
        rw [← sq_abs]
        linarith [pow_le_pow_left₀ (by norm_num) h_abs 2]
      have h_le : ρ / √2 ≤ ρ :=
        div_le_self hρ.le (Real.one_le_sqrt.mpr one_le_two)
      linarith [mul_le_mul_of_nonneg_left h_far hρ.le, neg_le_of_abs_le hs_abs,
        neg_le_of_abs_le hr_abs]
  linarith [mul_le_mul_of_nonneg_left h_drift hη]

end LeanSharp
