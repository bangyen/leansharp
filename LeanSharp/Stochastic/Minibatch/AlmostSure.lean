/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Convergence.Bridges
import LeanSharp.Stochastic.Minibatch.Diminishing
import Mathlib.Probability.Martingale.Convergence

/-!
# Almost-Sure Convergence of Minibatch ZSharp

This module proves that the loss converges along almost every trajectory under
diminishing schedules. The supermartingale is constructed, not assumed: the suboptimality
at step `t` plus all penalties still to come never increases in conditional expectation.

## Main definitions

* `minibatchPotential`: suboptimality plus the remaining penalties.

## Main theorems

* `minibatch_potential_supermartingale`: the potential is a supermartingale.
* `minibatch_almost_sure_convergence`: the loss converges almost surely.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory Filter

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 : W ι} {η ρ : ℕ → ℝ}
variable {π : ι → Λ} {Qp σsq : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- The suboptimality of the iterate plus the penalties of all later steps. -/
noncomputable def minibatchPotential (L : SmoothObjective ι) (w : ℕ → Ω → W ι)
    (P : ℕ → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  L.toFun (w t ω) + (∑' s, P (s + t) - sInf (Set.range L.toFun))

/-- **Potential Supermartingale**: each step pays its own penalty out of the reserve. -/
theorem minibatch_potential_supermartingale
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2)
    (h_sq : Summable fun t => η t ^ 2) (h_rad : Summable fun t => η t * ρ t ^ 2) :
    Supermartingale (minibatchPotential L (zsharpMinibatchSequence G w0 η ρ π Qp)
      fun t => minibatchPenalty L.smoothness |σsq| (η t) (ρ t)) ℱ ℙ := by
  set w := zsharpMinibatchSequence G w0 η ρ π Qp
  set P : ℕ → ℝ := fun t => minibatchPenalty L.smoothness |σsq| (η t) (ρ t) with hP
  have h_int (t : ℕ) : Integrable (fun ω => L.toFun (w t ω)) ℙ :=
    integrable_smooth_comp L (h.memLp_iterate hρ t)
  refine supermartingale_nat (fun t => ?_) (fun t => (h_int t).add (integrable_const _))
    fun t => ?_
  · exact (L.differentiable.continuous.comp_stronglyMeasurable (h.adapted t)).add
      stronglyMeasurable_const
  · have h_split : ∑' s, P (s + t) = P t + ∑' s, P (s + (t + 1)) := by
      have h_sum : Summable fun s => P (s + t) :=
        (summable_nat_add_iff t).mpr (summable_minibatchPenalty _ _ h_sq h_rad)
      rw [h_sum.tsum_eq_zero_add, zero_add]
      simp only [add_assoc, add_comm 1 t]
    have h_add := condExp_add (h_int (t + 1))
      (integrable_const (∑' s, P (s + (t + 1)) - sInf (Set.range L.toFun))) (ℱ t)
    rw [condExp_const (ℱ.le t)] at h_add
    filter_upwards [h_add, minibatch_conditional_descent h hη hρ h_tight t] with ω h1 h2
    have h_abs := minibatchPenalty_le_abs σsq (η t) (ρ t) L.smoothness.coe_nonneg
    have h_grad : 0 ≤ (η t / 4) * ‖gradient L.toFun (w t ω)‖ ^ 2 :=
      mul_nonneg (div_nonneg (hη t) zero_le_four) (sq_nonneg _)
    refine h1.trans_le ?_
    rw [Pi.add_apply, minibatchPotential, h_split]
    simp only [hP] at h_abs ⊢
    linarith

/-- **Almost-Sure Convergence**: if $\sum\eta_t^2$ and $\sum\eta_t\rho_t^2$ converge and
the loss is bounded below, then $L(w_t)$ converges along almost every trajectory. -/
theorem minibatch_almost_sure_convergence
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2)
    (h_bdd : BddBelow (Set.range L.toFun))
    (h_sq : Summable fun t => η t ^ 2) (h_rad : Summable fun t => η t * ρ t ^ 2) :
    ZSharpObjectiveAsConvergence L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp) := by
  set w := zsharpMinibatchSequence G w0 η ρ π Qp
  set P : ℕ → ℝ := fun t => minibatchPenalty L.smoothness |σsq| (η t) (ρ t)
  have h_super := minibatch_potential_supermartingale h hη hρ h_tight h_sq h_rad
  have h_nonneg (t : ℕ) (ω : Ω) : 0 ≤ minibatchPotential L w P t ω := by
    have h_inf := csInf_le h_bdd (Set.mem_range_self (w t ω))
    have h_tail : 0 ≤ ∑' s, P (s + t) := tsum_nonneg fun s =>
      minibatchPenalty_nonneg _ L.smoothness.coe_nonneg (abs_nonneg _) (hη _)
    unfold minibatchPotential
    linarith
  have h_bound (t : ℕ) : eLpNorm (-minibatchPotential L w P t) 1 ℙ ≤
      (𝔼[minibatchPotential L w P 0]).toNNReal := by
    rw [eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (h_super.integrable t)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (fun ω => ‖minibatchPotential L w P t ω‖) = minibatchPotential L w P t from
      funext fun ω => Real.norm_of_nonneg (h_nonneg t ω)]
    have h_le := h_super.setIntegral_le (Nat.zero_le t) MeasurableSet.univ
    rwa [setIntegral_univ, setIntegral_univ] at h_le
  have h_tail : Tendsto (fun t => ∑' s, P (s + t)) atTop (nhds 0) := tendsto_sum_nat_add P
  filter_upwards [h_super.neg.ae_tendsto_limitProcess h_bound] with ω hω
  refine ⟨_, ((hω.neg.sub h_tail).add_const (sInf (Set.range L.toFun))).congr fun t => ?_⟩
  simp only [Pi.neg_apply, neg_neg, minibatchPotential]
  ring

end LeanSharp
