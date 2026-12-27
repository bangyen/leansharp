/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.Alignment
import LeanSharp.Theory.Dynamics.Convergence

/-!
# Alignment Obstruction

This module records why `zsharp_convergence` targets a neighbourhood of the optimum. Exact
geometric convergence would follow from `AlignmentCondition` holding at every point, but
for a positive perturbation radius no smooth strongly convex objective satisfies it.

The condition bounds the perturbed gradient by $L\|w - w^*\|$, which vanishes at the
optimum. The perturbation keeps length $\rho$ arbitrarily close to the optimum, where
strong convexity forces the perturbed gradient to have norm about $\mu\rho$.

## Main theorems

* `inner_hadamard_self_nonneg`: Masking a vector never reverses its direction.
* `zsharpPerturbation_spec`: Away from critical points the ascent step has length exactly
  $\rho$ and does not oppose the gradient.
* `not_forall_alignment_of_pos_radius`: Pointwise alignment is unsatisfiable for $\rho > 0$.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- **Masked Direction**: a `0`/`1` mask keeps the inner product with the original vector
nonnegative. -/
lemma inner_hadamard_self_nonneg (g m : W ι) (hm : IsZeroOneMask m) :
    0 ≤ inner ℝ g (hadamard g m) := by
  rw [real_inner_comm, inner_hadamard_comm]
  apply Finset.sum_nonneg
  intro i _
  rcases hm i with h | h <;> rw [h]
  · rw [mul_zero, zero_mul]
  · rw [mul_one]
    exact mul_self_nonneg _

/-- **Ascent Step Specification**: where the gradient is nonzero, the ZSharp perturbation
has length exactly `ρ` and a nonnegative inner product with the gradient. -/
lemma zsharpPerturbation_spec (L : W ι → ℝ) (w : W ι) (π : ι → Λ) (ρ Qp : ℝ)
    (hρ : 0 < ρ) (hg : gradient L w ≠ 0) :
    ‖zsharpPerturbation L w π ρ Qp‖ = ρ ∧
      0 ≤ inner ℝ (gradient L w) (zsharpPerturbation L w π ρ Qp) := by
  have h_scaled (v : W ι) (hv : v ≠ 0) (h_inner : 0 ≤ inner ℝ (gradient L w) v) :
      ‖(ρ / ‖v‖) • v‖ = ρ ∧ 0 ≤ inner ℝ (gradient L w) ((ρ / ‖v‖) • v) := by
    have h_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    · rw [inner_smul_right]
      positivity
  simp only [zsharpPerturbation, samPerturbation]
  split_ifs with h_filtered h_grad
  · exact absurd (norm_eq_zero.mp h_grad) hg
  · exact h_scaled _ hg real_inner_self_nonneg
  · exact h_scaled _ (fun h => h_filtered (by rw [h, norm_zero]))
      (inner_hadamard_self_nonneg _ _ (percentileTailMask_isZeroOne _ π Qp))

/-- Alignment at the target forces it to be a critical point. -/
private lemma critical_of_alignment (L : StronglyConvexObjective ι) (w_star : W ι)
    (π : ι → Λ) (ρ Qp : ℝ) (hρ : 0 < ρ)
    (h_align : AlignmentCondition w_star w_star (gradient L.toFun
      (w_star + zsharpPerturbation L.toFun w_star π ρ Qp)) L.μ L.smoothness) :
    gradient L.toFun w_star = 0 := by
  by_contra h_ne
  obtain ⟨h_norm, h_inner⟩ := zsharpPerturbation_spec L.toFun w_star π ρ Qp hρ h_ne
  have h_bound := h_align.2
  rw [sub_self, norm_zero, mul_zero] at h_bound
  have h_mono := gradient_strongly_monotone L.strongly_convex w_star
    (w_star + zsharpPerturbation L.toFun w_star π ρ Qp)
  rw [add_sub_cancel_left, h_norm, norm_le_zero_iff.mp h_bound, zero_sub,
    inner_neg_left] at h_mono
  linarith [mul_pos L.strongly_convex.1 (pow_pos hρ 2)]

/-- **Alignment Obstruction**: for `ρ > 0` and at least one parameter, no smooth strongly
convex objective satisfies `AlignmentCondition` along the ZSharp update at every point,
whatever the target `w_star`, the layer partition and the percentile. -/
theorem not_forall_alignment_of_pos_radius [Nonempty ι] (L : StronglyConvexObjective ι)
    (w_star : W ι) (π : ι → Λ) (ρ Qp : ℝ) (hρ : 0 < ρ) :
    ¬ ∀ w : W ι, AlignmentCondition w w_star
      (gradient L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp)) L.μ L.smoothness := by
  intro h_align
  have hμ : 0 < L.μ := L.strongly_convex.1
  have hK : 0 ≤ (L.smoothness : ℝ) := L.smoothness.coe_nonneg
  have h_crit := critical_of_alignment L w_star π ρ Qp hρ (h_align w_star)
  have h_lower (v : W ι) : L.μ * ‖v - w_star‖ ≤ ‖gradient L.toFun v‖ := by
    have h_mono := gradient_strongly_monotone L.strongly_convex w_star v
    rw [h_crit, sub_zero] at h_mono
    have h_cs := real_inner_le_norm (gradient L.toFun v) (v - w_star)
    rcases (norm_nonneg (v - w_star)).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by nlinarith) h
  -- Pick a point at distance `d` from the optimum, small enough that `L * d < μ * (ρ - d)`.
  set d := L.μ * ρ / (2 * (L.μ + L.smoothness)) with hd
  have hd_pos : 0 < d := by positivity
  have hd_eq : d * (2 * (L.μ + L.smoothness)) = L.μ * ρ := by
    rw [hd]
    field_simp
  obtain ⟨u, hu⟩ := exists_norm_eq (W ι) hd_pos.le
  have h_dist : ‖w_star + u - w_star‖ = d := by rw [add_sub_cancel_left, hu]
  have h_grad_ne : gradient L.toFun (w_star + u) ≠ 0 := by
    intro h
    have h_low := h_lower (w_star + u)
    rw [h, norm_zero, h_dist] at h_low
    linarith [mul_pos hμ hd_pos]
  obtain ⟨h_norm, -⟩ := zsharpPerturbation_spec L.toFun (w_star + u) π ρ Qp hρ h_grad_ne
  have h_upper := (h_align (w_star + u)).2
  rw [h_dist] at h_upper
  set ε := zsharpPerturbation L.toFun (w_star + u) π ρ Qp
  have h_far : ρ - d ≤ ‖w_star + u + ε - w_star‖ := by
    have h_tri := norm_sub_norm_le ε (-u)
    rw [h_norm, norm_neg, hu] at h_tri
    rwa [show ε - -u = w_star + u + ε - w_star by abel] at h_tri
  have h_chain := (mul_le_mul_of_nonneg_left h_far hμ.le).trans
    ((h_lower (w_star + u + ε)).trans h_upper)
  nlinarith [mul_pos hμ hρ]

end LeanSharp
