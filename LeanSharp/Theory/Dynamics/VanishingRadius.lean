/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.Dynamics.Convergence
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exact Convergence With a Vanishing Radius

At a fixed radius ZSharp only reaches a neighbourhood of the optimum. This module proves
that it converges to the optimum itself when the radius tends to zero, for any small
enough learning rates with divergent sum. No rate is required of the radius.

## Main theorems

* `tendsto_zero_of_perturbed_contraction`: a contraction whose error term vanishes drives
  the sequence to zero.
* `zsharp_tendsto_of_vanishing_radius`: ZSharp converges to the optimum when $\rho_t \to 0$
  and $\sum\eta_t$ diverges.
-/

namespace LeanSharp

open Filter Topology

/-- **Perturbed Contraction**: if `e (t + 1) ≤ (1 - a t) * e t + a t * R t` with
`0 ≤ a t ≤ 1`, a divergent sum of `a` and `R` tending to zero, then `e` tends to zero. -/
theorem tendsto_zero_of_perturbed_contraction {e a R : ℕ → ℝ} (he : ∀ t, 0 ≤ e t)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (h_step : ∀ t, e (t + 1) ≤ (1 - a t) * e t + a t * R t)
    (h_sum : Tendsto (fun T => ∑ t ∈ Finset.range T, a t) atTop atTop)
    (hR : Tendsto R atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun t => hb.trans_le (he t),
    fun b hb => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hR.eventually_le_const (half_pos hb))
  have h_bound (k : ℕ) :
      e (N + k) ≤ b / 2 + Real.exp (-∑ i ∈ Finset.range k, a (N + i)) * e N := by
    induction k with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero, one_mul, add_zero]
      linarith
    | succ k ih =>
      have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha1 (N + k)))
      have h2 := mul_le_mul_of_nonneg_left (hN (N + k) (Nat.le_add_right N k)) (ha0 (N + k))
      have h3 := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (a (N + k)))
        (mul_nonneg (Real.exp_pos (-∑ i ∈ Finset.range k, a (N + i))).le (he N))
      rw [Finset.sum_range_succ, neg_add, Real.exp_add, ← add_assoc]
      linarith [h_step (N + k)]
  have h_tail : Tendsto (fun k => ∑ i ∈ Finset.range k, a (N + i)) atTop atTop := by
    have h_shift := tendsto_atTop_add_const_right atTop (-∑ t ∈ Finset.range N, a t)
      ((tendsto_add_atTop_iff_nat N).mpr h_sum)
    refine h_shift.congr fun k => ?_
    rw [add_comm k N, Finset.sum_range_add]
    ring
  have h_exp : Tendsto (fun k => b / 2 +
      Real.exp (-∑ i ∈ Finset.range k, a (N + i)) * e N) atTop (𝓝 (b / 2 + 0 * e N)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h_tail).mul_const _).const_add _
  rw [zero_mul, add_zero] at h_exp
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h_exp.eventually_lt_const (half_lt_self hb))
  refine eventually_atTop.mpr ⟨N + K, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_assoc]
  exact (h_bound (K + k)).trans_lt (hK _ (Nat.le_add_right K k))

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- **Exact Convergence**: on a smooth strongly convex loss, ZSharp with radii tending to
zero and learning rates of divergent sum with $\eta_t L^2 \le \mu/4$ converges to the
optimum from any starting point. -/
theorem zsharp_tendsto_of_vanishing_radius (L : StronglyConvexObjective ι) (w_star : W ι)
    (w : ℕ → W ι) (η ρ : ℕ → ℝ) (π : ι → Λ) (Qp : ℝ)
    (h_crit : gradient L.toFun w_star = 0)
    (h_step : ∀ t, w (t + 1) = zsharpStep L.toFun (w t) η t π (ρ t) Qp)
    (hη : ∀ t, 0 ≤ η t) (h_tight : ∀ t, η t * (L.smoothness : ℝ) ^ 2 ≤ L.μ / 4)
    (hμL : L.μ ≤ (L.smoothness : ℝ)) (hρ : ∀ t, 0 ≤ ρ t)
    (h_sum : Tendsto (fun T => ∑ t ∈ Finset.range T, η t) atTop atTop)
    (h_rad : Tendsto ρ atTop (𝓝 0)) : Tendsto w atTop (𝓝 w_star) := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  have h_floor : Tendsto (fun t => zsharpErrorFloor L.smoothness L.μ (ρ t)) atTop (𝓝 0) := by
    have h_sq := (h_rad.pow 2).const_mul (2 * (L.smoothness : ℝ) ^ 2 / L.μ ^ 2 + 1 / 2)
    rwa [zero_pow two_ne_zero, mul_zero] at h_sq
  have h_sq : Tendsto (fun t => ‖w t - w_star‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_perturbed_contraction (a := fun t => η t * L.μ)
      (fun t => sq_nonneg _) (fun t => mul_nonneg (hη t) hμ.le) (fun t => ?_) (fun t => ?_)
      ?_ h_floor
    · have h_pow : L.μ ^ 2 ≤ (L.smoothness : ℝ) ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      have h_le := (mul_le_mul_of_nonneg_left h_pow (hη t)).trans (h_tight t)
      nlinarith
    · rw [h_step t]
      exact zsharp_step_contraction ⟨L, w_star, ρ t, Qp, π, hρ t, h_crit⟩ η t (hη t)
        (h_tight t) (w t)
    · simp only [← Finset.sum_mul]
      exact h_sum.atTop_mul_const hμ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h_root := (Real.continuous_sqrt.tendsto 0).comp h_sq
  rw [Real.sqrt_zero] at h_root
  exact h_root.congr fun t => Real.sqrt_sq (norm_nonneg _)

end LeanSharp
