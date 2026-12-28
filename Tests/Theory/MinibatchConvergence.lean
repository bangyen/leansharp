/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Stochastic.Minibatch.AlmostSure
import LeanSharp.Stochastic.Minibatch.StronglyConvex
import Tests.Landscape.CosineDecays
import Tests.Theory.MinibatchNoise

/-!
# Minibatch Convergence with Random Noise

This module exists to show that the almost-sure and strongly convex results for minibatch
ZSharp apply to the coin-flip example of `Tests.Theory.MinibatchNoise`, with every
hypothesis discharged.

## Theorems

* `coin_almost_sure_convergence`: the loss converges along almost every flip sequence.
* `coin_strongly_convex_rate`: the `O(1/T)` rate with explicit constants.
-/

namespace LeanSharp.Tests

open LeanSharp.QuadraticBowl
open ProbabilityTheory MeasureTheory

local notation "W2" => W (Fin 2)

/-- **Fully Instantiated Almost-Sure Convergence** on the quadratic bowl, with
$\eta_t = 1/(4(t+1))$ and $\rho_t = 1/(t+1)$. -/
theorem coin_almost_sure_convergence (v w0 : W2) (Qp : ℝ) :
    ZSharpObjectiveAsConvergence toyLoss (zsharpMinibatchSequence (coinGradient v) w0
      (fun t => 1 / 4 * (1 / ((t : ℝ) + 1))) (fun t => 1 / ((t : ℝ) + 1)) (fun _ => ()) Qp) := by
  have h_shift (p : ℕ) (hp : 1 < p) : Summable fun t : ℕ => (1 / ((t : ℝ) + 1)) ^ p := by
    have h_base := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
    simpa only [Nat.cast_add, Nat.cast_one, one_div, inv_pow] using h_base
  refine minibatch_almost_sure_convergence (L := toyLossBundled.toSmoothObjective)
    (coin_oracle v w0 _ _ Qp) (fun t => by positivity) (fun t => by positivity)
    (fun t => ?_) ⟨0, ?_⟩ ?_ ?_
  · change 1 / 4 * (1 / ((t : ℝ) + 1)) * 2 ≤ 1 / 2
    have h_le : 1 / ((t : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left t.cast_nonneg)
    linarith
  · rintro _ ⟨w, rfl⟩
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · refine ((h_shift 2 (by norm_num)).mul_left (1 / 16)).congr fun t => ?_
    ring
  · refine ((h_shift 3 (by norm_num)).mul_left (1 / 4)).congr fun t => ?_
    ring

/-- **Fully Instantiated Strongly Convex Rate**: on the quadratic bowl with
$\eta_t = 2/(2(t+8))$, the expected squared distance to the minimum is within
$(8\|w_0\|^2 + 2\|v\|^2)/(T+8)$ of the floor $(5/2)\rho^2$. -/
theorem coin_strongly_convex_rate (v w0 : W2) (ρ Qp : ℝ) (hρ : 0 ≤ ρ) (T : ℕ) :
    𝔼[fun ω => ‖zsharpMinibatchSequence (coinGradient v) w0
        (fun t => 2 / (2 * ((t : ℝ) + 8))) (fun _ => ρ) (fun _ => ()) Qp T ω - 0‖ ^ 2] ≤
      (8 * ‖w0 - 0‖ ^ 2 + 8 * ‖v‖ ^ 2 / 2 ^ 2) / (T + 8) + zsharpErrorFloor 2 2 ρ := by
  refine minibatch_strongly_convex_rate (L := toyLossBundled) (coin_oracle v w0 _ _ Qp)
    (toyModel ρ Qp hρ).critical hρ (sq_nonneg _) (by norm_num) ?_ T
  change 8 * (2 : ℝ) ^ 2 ≤ 8 * 2 ^ 2
  exact le_refl _

end LeanSharp.Tests
