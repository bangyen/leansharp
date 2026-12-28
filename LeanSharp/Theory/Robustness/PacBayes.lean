/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Filters
import LeanSharp.Theory.Dynamics.Generalization
import LeanSharp.Theory.Dynamics.SamBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# PAC-Bayes Bounds for Filtered SAM

This module compares two sharpness bounds on the population risk, one with the full
gradient norm and one with the norm of the filtered gradient. Both are hypotheses. The
filtered one is the stronger hypothesis, so assuming it yields a smaller bound; nothing
here shows that filtering makes it true.

## Main definitions

* `ZSharpPacBayesBound`: A predicate for the generalization bound
  of a filtered objective in the Taylor regime.

## Main theorems

* `standard_bound_of_z_sharp`: Proves that a ZSharp PAC-Bayes bound implies
  a standard SAM sharpness bound.
* `exists_sharp_bound_not_z_sharp`: The converse fails wherever the filter removes energy.
* `z_sharp_pac_bayes_expected`: Proves that pointwise ZSharp bounds integrate
  to a distributional bound compatible with the general PAC-Bayes bound.
-/

namespace LeanSharp

open MeasureTheory Real NNReal

variable {ι : Type*} [Fintype ι]

/-- The ZSharp PAC-Bayes Bound Predicate.
    States that the population risk is bounded by the filtered empirical expansion. -/
def ZSharpPacBayesBound (L_D L_S : W ι → ℝ) (w : W ι) (ρ z : ℝ) (C : ℝ) : Prop :=
  L_D w ≤ L_S w + ‖filteredGradient (gradient L_S w) z‖ * ρ + C

/-- **ZSharp Generalization Hierarchy**:
    Any population risk bound that holds for Filtered SAM (ZSharp) also holds
    for standard SAM under the PAC-Bayes sharpness formulation. The filtered bound is
    therefore the stronger assumption. -/
theorem standard_bound_of_z_sharp (L_D L_S : W ι → ℝ) (w : W ι) (ρ z C : ℝ) (hρ : 0 ≤ ρ)
    (h_zs : ZSharpPacBayesBound L_D L_S w ρ z C) :
    PacBayesSharpnessBound L_D L_S w ρ C := by
  unfold ZSharpPacBayesBound at h_zs
  unfold PacBayesSharpnessBound
  have h_benefit := z_sharp_gap_benefit (gradient L_S w) z ρ hρ
  linarith

/-- **The Converse Fails**: where the filter shrinks the gradient and `ρ > 0`, some population
risk satisfies the standard sharpness bound and violates the filtered one. -/
theorem exists_sharp_bound_not_z_sharp (L_S : W ι → ℝ) (w : W ι) (ρ z C : ℝ) (hρ : 0 < ρ)
    (h_shrinks : ‖filteredGradient (gradient L_S w) z‖ < ‖gradient L_S w‖) :
    ∃ L_D : W ι → ℝ, PacBayesSharpnessBound L_D L_S w ρ C ∧
      ¬ ZSharpPacBayesBound L_D L_S w ρ z C := by
  refine ⟨fun v => L_S v + ‖gradient L_S v‖ * ρ + C, le_refl _, fun h => ?_⟩
  unfold ZSharpPacBayesBound at h
  linarith [mul_lt_mul_of_pos_right h_shrinks hρ]

/-- **ZSharp to Distributional PAC-Bayes**:
    A pointwise `ZSharpPacBayesBound` integrates to an expected-risk inequality
    under any probability measure `P`, establishing `ZSharpPacBayesBound` as a
    pointwise special case of `PacBayesGeneralizationBound`. -/
theorem z_sharp_pac_bayes_expected {L_D L_S : W ι → ℝ} (P : Measure (W ι))
    [hP : IsProbabilityMeasure P] (ρ z C : ℝ)
    (h : ∀ w, ZSharpPacBayesBound L_D L_S w ρ z C)
    (h_D : Integrable L_D P)
    (h_S : Integrable L_S P)
    (h_f : Integrable (fun w => ‖filteredGradient (gradient L_S w) z‖ * ρ) P) :
    ∫ w, L_D w ∂P ≤ ∫ w, L_S w ∂P +
        ∫ w, ‖filteredGradient (gradient L_S w) z‖ * ρ ∂P + C := by
  have h_ae : ∀ᵐ w ∂P, L_D w ≤
      L_S w + ‖filteredGradient (gradient L_S w) z‖ * ρ + C :=
    Filter.Eventually.of_forall h
  have h_bnd := integral_mono_ae h_D
    (h_S.add h_f |>.add (integrable_const C)) h_ae
  have h_bnd' : ∫ w, L_D w ∂P ≤ ∫ w, L_S w ∂P +
      ∫ w, ‖filteredGradient (gradient L_S w) z‖ * ρ ∂P + C := by
    have h1 := integral_add (h_S.add h_f) (integrable_const C) (μ := P)
    have h2 := integral_add h_S h_f (μ := P)
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h3 : ∫ a, (L_S + fun w => ‖filteredGradient (gradient L_S w) z‖ * ρ) a ∂P =
        ∫ a, L_S a ∂P + ∫ a, ‖filteredGradient (gradient L_S a) z‖ * ρ ∂P := h2
    have h_bnd2 : ∫ x, L_D x ∂P ≤
        ∫ a, (L_S a + ‖filteredGradient (gradient L_S a) z‖ * ρ) + C ∂P := h_bnd
    have h4 : ∫ a, (L_S a + ‖filteredGradient (gradient L_S a) z‖ * ρ) + C ∂P =
        ∫ a, (L_S + fun w => ‖filteredGradient (gradient L_S w) z‖ * ρ) a + C ∂P := rfl
    linarith [h_bnd2, h4 ▸ h_bnd2, h1, h3]
  exact h_bnd'

end LeanSharp
