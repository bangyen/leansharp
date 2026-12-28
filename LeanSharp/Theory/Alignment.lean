/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Models
import LeanSharp.Theory.Robustness.SensitivityBounds
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Basic

namespace LeanSharp

open Real InnerProductSpace ProbabilityTheory MeasureTheory BigOperators

/-!
# Alignment Theory

This module defines when a descent direction is aligned with a target point and shows
how alignment survives Z-score filtering.

## Main definitions

* `AlignmentCondition`: Deterministic descent direction alignment.

## Main theorems

* `inner_hadamard_comm`: Geometric identity for Hadamard products.
* `alignment_filtered_gradient`: Proof that Z-score filtering preserves alignment.
* `alignment_condition_of_signal_noise`: Bridge theorem for stochastic models.
* `alignment_of_sam_signal_conditions`: Derives pointwise alignment from
  signal-noise conditions on the SAM-perturbed gradient.
-/

variable {ι : Type*} [Fintype ι]

/-- **Deterministic Alignment Condition**: A descent direction `g` is $(\mu, L)$-aligned
    relative to a target `w_star` if it has sufficient inner product and bounded norm. -/
def AlignmentCondition (w w_star : W ι) (g : W ι) (μ L_smooth : ℝ) : Prop :=
  μ * ‖w - w_star‖^2 ≤ @inner ℝ _ _ g (w - w_star) ∧
  ‖g‖ ≤ L_smooth * ‖w - w_star‖

/-- **Hadamard Inner Product Identity**:
    The inner product of a Hadamard product `hadamard a b` with `v` is the
    sum over components of `a_i * b_i * v_i`. -/
lemma inner_hadamard_comm (a b v : W ι) :
    inner ℝ (hadamard a b) v = ∑ i, (WithLp.equiv 2 (ι → ℝ) a i) * (WithLp.equiv 2 (ι → ℝ) b i)
      * (WithLp.equiv 2 (ι → ℝ) v i) := by
  let r := WithLp.equiv 2 (ι → ℝ)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Star.star, id_eq, WithLp.equiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  -- Projections for the components
  have h_a : a.ofLp i = r a i := rfl
  have h_b : b.ofLp i = r b i := rfl
  have h_v : v.ofLp i = r v i := rfl
  -- Dimensional equality handles the Hadamard expansion
  have h_had : (hadamard a b).ofLp i = r a i * r b i := rfl
  rw [h_had, h_v, h_a, h_b]
  ring

/-- **Filtered Alignment Preservation (Deterministic)**:
    If the Z-score filter only removes components that do not contribute
    positively to the alignment with `v`, then the filtered gradient
    preserves (or improves) the original alignment. -/
theorem alignment_filtered_gradient
    (g v : W ι) (μ z : ℝ)
    (h_align : μ * ‖v‖ ^ 2 ≤ inner ℝ g v)
    (h_filter_safe : ∀ i, (WithLp.equiv 2 (ι → ℝ) (zScoreMask g z)) i = 0 →
      (WithLp.equiv 2 (ι → ℝ) v i) * (WithLp.equiv 2 (ι → ℝ) g i) ≤ 0) :
    μ * ‖v‖ ^ 2 ≤ inner ℝ (filteredGradient g z) v := by
  unfold filteredGradient
  rw [inner_hadamard_comm]
  apply h_align.trans
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Star.star, id_eq]
  apply Finset.sum_le_sum
  intro i _
  let r := WithLp.equiv 2 (ι → ℝ)
  -- Show mask value is 0 or 1
  have h_m_val : r (zScoreMask g z) i = 1 ∨ r (zScoreMask g z) i = 0 := by
    unfold zScoreMask
    erw [Equiv.apply_symm_apply]
    split_ifs
    · left; rfl
    · right; rfl
  by_cases h_m1 : r (zScoreMask g z) i = 1
  · rw [h_m1]
    have h_g : g.ofLp i = r g i := rfl
    have h_v : v.ofLp i = r v i := rfl
    rw [h_g, h_v]
    simp only [mul_one]
    linarith
  · have h0 : r (zScoreMask g z) i = 0 := by
      cases h_m_val
      · contradiction
      · assumption
    rw [h0]
    simp only [mul_zero, zero_mul]
    have h_g : g.ofLp i = r g i := rfl
    have h_v : v.ofLp i = r v i := rfl
    rw [h_g, h_v]
    exact h_filter_safe i h0

/-- **Stochastic Alignment Bridge**:
    If a signal-noise model's observation satisfies the safety condition
    (filtering only bad components), then the `AlignmentCondition` holds. -/
theorem alignment_condition_of_signal_noise (Ω : Type*) [MeasureSpace Ω]
    (w w_star : W ι) (z μ L_smooth : ℝ) (ω : Ω) (m : SignalNoiseModel ι Ω)
    (h_align : μ * ‖w - w_star‖ ^ 2 ≤ inner ℝ (m.observed ω) (w - w_star))
    (h_norm : ‖filteredGradient (m.observed ω) z‖ ≤ L_smooth * ‖w - w_star‖)
    (h_safe : ∀ i, (WithLp.equiv 2 (ι → ℝ) (zScoreMask (m.observed ω) z)) i = 0 →
      (WithLp.equiv 2 (ι → ℝ) (w - w_star) i) * (WithLp.equiv 2 (ι → ℝ) (m.observed ω) i) ≤ 0) :
    AlignmentCondition w w_star (filteredGradient (m.observed ω) z) μ L_smooth := by
  constructor
  · exact alignment_filtered_gradient (m.observed ω) (w - w_star) μ z h_align h_safe
  · exact h_norm

/-- **Alignment from SAM signal conditions**: the `AlignmentCondition` at a point `w`
can be derived via the alignment bridge from signal-noise conditions on the SAM-perturbed
gradient there. This is a pointwise statement: for `ρ > 0` the analogous condition along the
ZSharp update cannot hold at every point (`not_forall_alignment_of_pos_radius`), so
`zsharp_convergence` does not assume it. -/
theorem alignment_of_sam_signal_conditions (Ω : Type*) [MeasureSpace Ω] (ω : Ω)
    (L : W ι → ℝ) (w w_star : W ι) (ρ z μ L_smooth : ℝ)
    (h_align : μ * ‖w - w_star‖ ^ 2 ≤
      inner ℝ (gradient L (w + samPerturbation L w ρ)) (w - w_star))
    (h_norm : ‖filteredGradient (gradient L (w + samPerturbation L w ρ)) z‖ ≤
      L_smooth * ‖w - w_star‖)
    (h_safe : ∀ i : ι,
      (WithLp.equiv 2 (ι → ℝ) (zScoreMask (gradient L (w + samPerturbation L w ρ)) z)) i = 0 →
      (WithLp.equiv 2 (ι → ℝ) (w - w_star) i) *
        (WithLp.equiv 2 (ι → ℝ) (gradient L (w + samPerturbation L w ρ)) i) ≤ 0) :
    AlignmentCondition w w_star
      (filteredGradient (gradient L (w + samPerturbation L w ρ)) z) μ L_smooth := by
  let g : W ι := gradient L (w + samPerturbation L w ρ)
  let m : SignalNoiseModel ι Ω := {
    g_true := g,
    noise := fun _ => 0,
    h_mean := by simp only [integral_zero],
    h_int := integrable_zero _ _ _
  }
  have h_obs : m.observed ω = g := by
    dsimp only [SignalNoiseModel.observed, m]
    simp only [add_zero]
  have h_align' : μ * ‖w - w_star‖ ^ 2 ≤ inner ℝ (m.observed ω) (w - w_star) := by
    simpa only [g, h_obs] using h_align
  have h_norm' : ‖filteredGradient (m.observed ω) z‖ ≤ L_smooth * ‖w - w_star‖ := by
    simpa only [g, h_obs] using h_norm
  have h_safe' : ∀ i : ι,
      (WithLp.equiv 2 (ι → ℝ) (zScoreMask (m.observed ω) z)) i = 0 →
      (WithLp.equiv 2 (ι → ℝ) (w - w_star) i) * (WithLp.equiv 2 (ι → ℝ) (m.observed ω) i) ≤ 0 := by
    intro i hi
    have h_hi : (WithLp.equiv 2 (ι → ℝ) (zScoreMask g z)) i = 0 := by
      simpa only [g, h_obs] using hi
    simpa only [g, h_obs] using h_safe i h_hi
  simpa only [g, h_obs] using alignment_condition_of_signal_noise Ω w w_star z μ L_smooth ω m
    h_align' h_norm' h_safe'

end LeanSharp
