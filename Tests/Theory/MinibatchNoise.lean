/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Examples.QuadraticBowl
import LeanSharp.Stochastic.Minibatch.Diminishing
import LeanSharp.Stochastic.Minibatch.Rate
import Mathlib.Analysis.PSeries
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Minibatch ZSharp with Random Noise

This module exists to show that the hypotheses of `minibatch_nonconvex_rate` are met by
genuinely random noise. The loss is the quadratic bowl and the minibatch gradient is
$\nabla L(w) \pm v$, with the sign decided by a fresh fair coin at every step.

## Definitions

* `fairCoin`: the law of one fair coin flip.
* `coinSign`: the sign attached to a coin flip.
* `coinGradient`: the gradient field with coin-flip noise.
* `coinFiltration`: the information in the flips before step `t`.

## Theorems

* `integral_coinSign`: the sign has mean zero.
* `coin_iterate_congr`: the iterate depends only on earlier flips.
* `coin_oracle`: the coin-flip gradient satisfies `MinibatchOracle`.
* `coin_minibatch_rate`: the rate with every hypothesis discharged.
* `coin_liminf_gradient`: convergence under the schedules `1/(4(t+1))` and `1/(t+1)`.
-/

namespace LeanSharp.Tests

open LeanSharp.QuadraticBowl
open ProbabilityTheory MeasureTheory

local notation "W2" => W (Fin 2)

/-- The law of one fair coin flip. -/
noncomputable abbrev fairCoin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The sample space of infinitely many independent fair coin flips. -/
noncomputable scoped instance : MeasureSpace (ℕ → Bool) where
  volume := Measure.infinitePi fun _ => fairCoin

scoped instance : IsProbabilityMeasure (volume : Measure (ℕ → Bool)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => fairCoin))

/-- The sign attached to a coin flip. -/
def coinSign (b : Bool) : ℝ := if b then 1 else -1

/-- The quadratic-bowl gradient with additive noise `±v`. -/
noncomputable def coinGradient (v : W2) (t : ℕ) (ω : ℕ → Bool) (w : W2) : W2 :=
  gradient toyLoss w + coinSign (ω t) • v

/-- The information in the flips before step `t`. -/
def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := MeasurableSpace.comap (Finset.range t).restrict inferInstance
  mono' s t hst := by
    have h_sub : Finset.range s ⊆ Finset.range t := Finset.range_mono hst
    change MeasurableSpace.comap (Finset.range s).restrict inferInstance ≤ _
    rw [show (Finset.range s).restrict (π := fun _ => Bool) =
      Finset.restrict₂ h_sub ∘ (Finset.range t).restrict from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ h_sub).comap_le
  le' t := (Finset.measurable_restrict _).comap_le

/-- **Mean-Zero Sign**: the sign of a fair coin averages to zero. -/
theorem integral_coinSign (t : ℕ) (v : W2) :
    𝔼[fun ω : ℕ → Bool => coinSign (ω t) • v] = 0 := by
  have h_map := (measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoin) t).map_eq
  have h_meas : AEStronglyMeasurable (fun b : Bool => coinSign b • v)
      (Measure.map (Function.eval t) (Measure.infinitePi fun _ : ℕ => fairCoin)) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have h_int := integral_map (μ := Measure.infinitePi fun _ : ℕ => fairCoin)
    (φ := Function.eval t) (measurable_pi_apply t).aemeasurable h_meas
  rw [h_map, PMF.integral_eq_sum] at h_int
  refine h_int.symm.trans ?_
  simp only [Fintype.sum_bool, coinSign, if_true, Bool.false_eq_true, if_false, neg_smul,
    smul_neg, PMF.uniformOfFintype_apply, add_neg_cancel]

/-- **Causality**: the iterate at step `t` depends only on the flips before `t`. -/
theorem coin_iterate_congr (v w0 : W2) (η ρ : ℕ → ℝ) (Qp : ℝ) (t : ℕ) (ω ω' : ℕ → Bool)
    (h : ∀ k < t, ω k = ω' k) :
    zsharpMinibatchSequence (coinGradient v) w0 η ρ (fun _ => ()) Qp t ω =
      zsharpMinibatchSequence (coinGradient v) w0 η ρ (fun _ => ()) Qp t ω' := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h_field : coinGradient v t ω = coinGradient v t ω' := by
      funext w
      rw [coinGradient, coinGradient, h t (Nat.lt_succ_self t)]
    rw [zsharpMinibatchSequence, zsharpMinibatchSequence, h_field,
      ih fun k hk => h k (hk.trans (Nat.lt_succ_self t))]

/-- The iterate is measurable with respect to the earlier flips. -/
private lemma coin_adapted (v w0 : W2) (η ρ : ℕ → ℝ) (Qp : ℝ) (t : ℕ) :
    StronglyMeasurable[coinFiltration t]
      (zsharpMinibatchSequence (coinGradient v) w0 η ρ (fun _ => ()) Qp t) := by
  let extend (x : Finset.range t → Bool) (k : ℕ) : Bool :=
    if hk : k ∈ Finset.range t then x ⟨k, hk⟩ else false
  have h_factor : zsharpMinibatchSequence (coinGradient v) w0 η ρ (fun _ => ()) Qp t =
      (fun x => zsharpMinibatchSequence (coinGradient v) w0 η ρ (fun _ => ()) Qp t
        (extend x)) ∘ (Finset.range t).restrict := by
    funext ω
    refine coin_iterate_congr v w0 η ρ Qp t _ _ fun k hk => ?_
    simp only [extend, Finset.mem_range, hk, dif_pos, Finset.restrict]
  rw [h_factor]
  exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)

/-- The current flip is independent of the earlier ones. -/
private lemma coin_indep (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool => ω t) inferInstance)
      (coinFiltration t) ℙ := by
  have h_indep : iIndepFun (fun k (ω : ℕ → Bool) => ω k) ℙ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ b => b)
      fun _ => measurable_id
  have h_pair := h_indep.indepFun_finset {t} (Finset.range t)
    (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self) measurable_pi_apply
  let i : ({t} : Finset ℕ) := ⟨t, Finset.mem_singleton_self t⟩
  exact h_pair.comp (φ := fun x : ({t} : Finset ℕ) → Bool => x i) (ψ := id)
    (measurable_pi_apply i) measurable_id

/-- **Non-Vacuous Oracle**: coin-flip noise on the quadratic bowl satisfies every field of
`MinibatchOracle`, with variance `‖v‖²`. -/
theorem coin_oracle (v w0 : W2) (η ρ : ℕ → ℝ) (Qp : ℝ) :
    MinibatchOracle toyLossBundled.toSmoothObjective (coinGradient v)
      (zsharpMinibatchSequence (coinGradient v) w0 η ρ (fun _ => ()) Qp)
      coinFiltration (‖v‖ ^ 2) := by
  have h_noise (t : ℕ) : minibatchNoise toyLossBundled.toFun (coinGradient v)
      (zsharpMinibatchSequence (coinGradient v) w0 η ρ (fun _ => ()) Qp) t =
      fun ω => coinSign (ω t) • v := by
    funext ω
    exact add_sub_cancel_left _ _
  have h_norm (b : Bool) : ‖coinSign b • v‖ = ‖v‖ := by
    cases b <;> simp only [coinSign, if_true, Bool.false_eq_true, if_false, neg_smul,
      one_smul, norm_neg]
  have h_meas (t : ℕ) : StronglyMeasurable[MeasurableSpace.comap
      (fun ω : ℕ → Bool => ω t) inferInstance] fun ω => coinSign (ω t) • v :=
    (StronglyMeasurable.of_discrete (f := fun b : Bool => coinSign b • v)).comp_measurable
      (comap_measurable _)
  have h_le (t : ℕ) : MeasurableSpace.comap (fun ω : ℕ → Bool => ω t) inferInstance ≤
      (inferInstance : MeasurableSpace (ℕ → Bool)) := (measurable_pi_apply t).comap_le
  refine ⟨fun t ω => ?_, coin_adapted v w0 η ρ Qp, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [coinGradient, coinGradient, dist_add_right]
    exact toyLossBundled.lipschitz.dist_le_mul x y
  · rw [h_noise]
    exact MemLp.of_bound ((h_meas t).mono (h_le t)).aestronglyMeasurable ‖v‖
      (Filter.Eventually.of_forall fun ω => (h_norm (ω t)).le)
  · rw [h_noise]
    refine (condExp_indep_eq (h_le t) (coinFiltration.le t) (h_meas t)
      (coin_indep t)).trans ?_
    rw [integral_coinSign]
    rfl
  · rw [h_noise]
    simp only [h_norm]
    rw [condExp_const (coinFiltration.le t)]

/-- **Fully Instantiated Minibatch Rate**: ZSharp with coin-flip gradient noise `±v` on the
quadratic bowl, from any start, for every percentile and radius. -/
theorem coin_minibatch_rate (v w0 : W2) (ρ Qp : ℝ) (hρ : 0 ≤ ρ) (T : ℕ) (hT : 0 < T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        𝔼[fun ω => ‖gradient toyLoss (zsharpMinibatchSequence (coinGradient v) w0
          (fun _ => 1 / 4) (fun _ => ρ) (fun _ => ()) Qp t ω)‖ ^ 2] ≤
      4 * (toyLoss w0 - sInf (Set.range toyLoss)) / (1 / 4 * T) +
        4 * 2 * (1 / 4) * ‖v‖ ^ 2 + 6 * 2 ^ 2 * ρ ^ 2 := by
  refine minibatch_nonconvex_rate (L := toyLossBundled.toSmoothObjective)
    (coin_oracle v w0 (fun _ => 1 / 4) (fun _ => ρ) Qp) (by norm_num) hρ ?_ ?_ T hT
  · change (1 / 4 : ℝ) * 2 ≤ 1 / 2
    norm_num
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Fully Instantiated Diminishing Schedule**: with $\eta_t = 1/(4(t+1))$ and
$\rho_t = 1/(t+1)$, the expected squared gradient norm has limit inferior zero on the
quadratic bowl despite the persistent coin-flip noise. -/
theorem coin_liminf_gradient (v w0 : W2) (Qp : ℝ) :
    Filter.liminf (fun t => 𝔼[fun ω => ‖gradient toyLoss
      (zsharpMinibatchSequence (coinGradient v) w0 (fun t => 1 / 4 * (1 / ((t : ℝ) + 1)))
        (fun t => 1 / ((t : ℝ) + 1)) (fun _ => ()) Qp t ω)‖ ^ 2]) Filter.atTop = 0 := by
  have h_shift (p : ℕ) (hp : 1 < p) : Summable fun t : ℕ => (1 / ((t : ℝ) + 1)) ^ p := by
    have h_base := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
    simpa only [Nat.cast_add, Nat.cast_one, one_div, inv_pow] using h_base
  refine minibatch_liminf_gradient (L := toyLossBundled.toSmoothObjective)
    (coin_oracle v w0 _ _ Qp) (fun t => by positivity) (fun t => by positivity)
    (fun t => ?_) ⟨0, ?_⟩ ?_ ?_ ?_
  · change 1 / 4 * (1 / ((t : ℝ) + 1)) * 2 ≤ 1 / 2
    have h_le : 1 / ((t : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left t.cast_nonneg)
    linarith
  · rintro _ ⟨w, rfl⟩
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [summable_mul_left_iff (by norm_num)]
    intro h_sum
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp ?_)
    simpa only [Nat.cast_add, Nat.cast_one] using h_sum
  · refine ((h_shift 2 (by norm_num)).mul_left (1 / 16)).congr fun t => ?_
    ring
  · refine ((h_shift 3 (by norm_num)).mul_left (1 / 4)).congr fun t => ?_
    ring

end LeanSharp.Tests
