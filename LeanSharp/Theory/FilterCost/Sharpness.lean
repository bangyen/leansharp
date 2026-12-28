/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.FilterCost.Ascent

/-!
# ZSharp and the SAM Objective

SAM minimizes the largest loss in a ball of radius `ρ`, `samObjective`. This module
evaluates that objective to second order in `ρ` and bounds how much of it the ZSharp step
misses.

## Main theorems

* `bddAbove_perturbed_loss`: a smooth loss is bounded on the ball.
* `abs_samObjective_sub_le`: the objective is $L(w) + \rho\|g\|$ up to $K\rho^2/2$.
* `loss_zsharp_le_samObjective`: the ZSharp step never overestimates the objective.
* `samObjective_sub_zsharp_ge`: it falls short by at least
  $\rho(\|g\| - \|g_\Omega\|) - K\rho^2$.
* `samObjective_sub_zsharp_le`: and by at most $\rho(\|g\| - \|g_\Omega\|) + K\rho^2$.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- Every loss in the ball is at most `L w + ρ * ‖g‖ + K / 2 * ρ ^ 2`. -/
private lemma perturbed_loss_le (L : SmoothObjective ι) (w : W ι) {ρ : ℝ} :
    ∀ x ∈ L.toFun '' ((fun ε => w + ε) '' perturbationNeighborhood ρ),
      x ≤ L.toFun w + ρ * ‖gradient L.toFun w‖ + (L.smoothness : ℝ) / 2 * ρ ^ 2 := by
  rintro _ ⟨_, ⟨ε, hε, rfl⟩, rfl⟩
  have h_norm : ‖ε‖ ≤ ρ := mem_closedBall_zero_iff.mp hε
  have h_inner := (real_inner_le_norm (gradient L.toFun w) ε).trans
    (mul_le_mul_of_nonneg_left h_norm (norm_nonneg _))
  have h_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ε) h_norm 2)
    (by positivity : 0 ≤ (L.smoothness : ℝ) / 2)
  linarith [smooth_descent L w ε]

/-- A smooth loss is bounded above on the perturbation ball. -/
theorem bddAbove_perturbed_loss (L : SmoothObjective ι) (w : W ι) (ρ : ℝ) :
    BddAbove (L.toFun '' ((fun ε => w + ε) '' perturbationNeighborhood ρ)) :=
  ⟨_, perturbed_loss_le L w⟩

/-- Any point of the ball bounds the SAM objective from below. -/
private lemma le_samObjective (L : SmoothObjective ι) (w ε : W ι) {ρ : ℝ} (hε : ‖ε‖ ≤ ρ) :
    L.toFun (w + ε) ≤ samObjective L.toFun w ρ :=
  le_csSup (bddAbove_perturbed_loss L w ρ)
    ⟨w + ε, ⟨ε, mem_closedBall_zero_iff.mpr hε, rfl⟩, rfl⟩

/-- **SAM Objective to Second Order**: the largest loss in the ball is `L w + ρ * ‖g‖` up
to `K / 2 * ρ ^ 2`. -/
theorem abs_samObjective_sub_le (L : SmoothObjective ι) (w : W ι) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |samObjective L.toFun w ρ - (L.toFun w + ρ * ‖gradient L.toFun w‖)| ≤
      (L.smoothness : ℝ) / 2 * ρ ^ 2 := by
  have h_upper : samObjective L.toFun w ρ ≤ _ := csSup_le
    ⟨_, w + 0, ⟨0, mem_closedBall_zero_iff.mpr (norm_zero.trans_le hρ), rfl⟩, rfl⟩
    (perturbed_loss_le L w (ρ := ρ))
  have h_norm := norm_samPerturbation_le L.toFun w ρ hρ
  have h_sam := smooth_ascent_lower L w (samPerturbation L.toFun w ρ)
  have h_inner : inner ℝ (gradient L.toFun w) (samPerturbation L.toFun w ρ) =
      ρ * ‖gradient L.toFun w‖ := by
    simp only [samPerturbation]
    split_ifs with h
    · rw [inner_zero_right, h, mul_zero]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
  have h_sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h_norm 2)
    (by positivity : 0 ≤ (L.smoothness : ℝ) / 2)
  rw [h_inner] at h_sam
  rw [abs_le]
  constructor <;> linarith [le_samObjective L w _ h_norm]

/-- The ZSharp step evaluates the loss inside the ball, so it never overestimates the SAM
objective. -/
theorem loss_zsharp_le_samObjective (L : SmoothObjective ι) (w : W ι) (π : ι → Λ)
    (ρ Qp : ℝ) (hρ : 0 ≤ ρ) :
    L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp) ≤ samObjective L.toFun w ρ :=
  le_samObjective L w _ (norm_zsharpPerturbation_le L.toFun w π ρ Qp hρ)

/-- **ZSharp Underestimates Sharpness**: if the filter keeps something nonzero, the loss
at the ZSharp point falls short of the SAM objective by at least the first-order cost of
filtering, minus `K * ρ ^ 2`. -/
theorem samObjective_sub_zsharp_ge (L : SmoothObjective ι) (w : W ι) (π : ι → Λ)
    (ρ Qp : ℝ) (hρ : 0 ≤ ρ)
    (h_ne : ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖ ≠ 0) :
    ρ * (‖gradient L.toFun w‖ - ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖) -
        (L.smoothness : ℝ) * ρ ^ 2 ≤
      samObjective L.toFun w ρ - L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp) := by
  linarith [sam_gain_sub_zsharp_gain_ge L w π ρ Qp hρ h_ne,
    le_samObjective L w _ (norm_samPerturbation_le L.toFun w ρ hρ)]

/-- **The Shortfall Is First-Order Exact**: the loss at the ZSharp point falls short of the
SAM objective by at most the first-order cost of filtering plus `K * ρ ^ 2`. -/
theorem samObjective_sub_zsharp_le (L : SmoothObjective ι) (w : W ι) (π : ι → Λ)
    (ρ Qp : ℝ) (hρ : 0 ≤ ρ)
    (h_ne : ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖ ≠ 0) :
    samObjective L.toFun w ρ - L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp) ≤
      ρ * (‖gradient L.toFun w‖ - ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖) +
        (L.smoothness : ℝ) * ρ ^ 2 := by
  linarith [(abs_le.mp (abs_samObjective_sub_le L w hρ)).2,
    (abs_le.mp (abs_zsharp_gain_sub_le L w π ρ Qp hρ h_ne)).1]

end LeanSharp
