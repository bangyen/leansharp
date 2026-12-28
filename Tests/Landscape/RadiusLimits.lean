/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Theory.Dynamics.FloorNecessity
import LeanSharp.Theory.Dynamics.SharperFloor
import LeanSharp.Theory.Dynamics.VanishingRadius
import LeanSharp.Theory.ImplicitRegularizer
import Mathlib.Analysis.PSeries

/-!
# Radius Limit Tests

This module exists to contrast a fixed and a vanishing radius on one concrete loss, and to
record how small layers interact with the filter.

## Theorems

* `halfSquare_fixed_radius_cycles`: at a fixed radius some run never approaches the optimum.
* `halfSquare_vanishing_radius_converges`: with `ρ_t = 1/(t+1)` every run converges.
* `halfSquare_decaying_rate_converges`: with `η_t = 1/(4(t+1))` every run converges even at a
  fixed radius.
* `pair_layer_filtered_eq_zero`: a layer of two coordinates is always filtered to zero, so
  two-dimensional single-layer examples use the fallback to SAM.
-/

namespace LeanSharp.Tests

open Filter Topology

/-- **A Fixed Radius Is Not Enough**: at learning rate `1/4` and radius one, some ZSharp run
on $\|w\|^2/2$ stays at distance `1/7` from the optimum. -/
theorem halfSquare_fixed_radius_cycles : ∃ w0 : W (Fin 3), ∀ t,
    ‖zsharpSequence (halfSquare (Fin 3)).toFun w0 (fun _ => 1 / 4) (fun _ => ()) 1
      (1 / 3) t‖ = 1 / 7 := by
  obtain ⟨w0, -, h⟩ := exists_zsharp_two_cycle (η := 1 / 4) (ρ := 1) (by norm_num)
    (by norm_num) one_pos
  refine ⟨w0, fun t => (h t).trans (by norm_num)⟩

/-- **A Vanishing Radius Is Enough**: at the same learning rate with radii `1/(t+1)`, every
ZSharp run on the same loss converges to the optimum. -/
theorem halfSquare_vanishing_radius_converges (w : ℕ → W (Fin 3)) (Qp : ℝ)
    (h_step : ∀ t, w (t + 1) = zsharpStep (halfSquare (Fin 3)).toFun (w t)
      (fun _ => 1 / 4) t (fun _ => ()) (1 / ((t : ℝ) + 1)) Qp) :
    Tendsto w atTop (𝓝 0) := by
  refine zsharp_tendsto_of_vanishing_radius (halfSquare (Fin 3)) 0 w (fun _ => 1 / 4)
    (fun t => 1 / ((t : ℝ) + 1)) (fun _ => ()) Qp (gradient_halfSquare 0) h_step
    (fun _ => by norm_num) (fun _ => ?_) (le_refl (1 : ℝ)) (fun t => by positivity) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  · change 1 / 4 * (1 : ℝ) ^ 2 ≤ 1 / 4
    norm_num
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)

/-- **A Decaying Learning Rate Is Enough on a Quadratic**: with `η_t = 1/(4(t+1))` every
ZSharp run on the same loss converges to the optimum at any fixed radius. -/
theorem halfSquare_decaying_rate_converges (w0 : W (Fin 3)) (ρ Qp : ℝ) (hρ : 0 ≤ ρ) :
    Tendsto (zsharpSequence (halfSquare (Fin 3)).toFun w0
      (fun t => 1 / 4 * (1 / ((t : ℝ) + 1))) (fun _ => ()) ρ Qp) atTop (𝓝 0) := by
  have h_grad (v : W (Fin 3)) : gradient (halfSquare (Fin 3)).toFun v = v :=
    gradient_halfSquare v
  have h_hess : HasTaylorHessian (halfSquare (Fin 3)).toFun
      (fun _ => ContinuousLinearMap.id ℝ (W (Fin 3))) 0 := by
    refine ⟨le_rfl, fun _ x y => rfl, fun a b => ?_⟩
    rw [h_grad, h_grad, ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_mul]
  have h_le (t : ℕ) : 1 / ((t : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left t.cast_nonneg)
  refine zsharp_tendsto_quadratic (halfSquare (Fin 3)) w0 0 _ (fun _ => ()) ρ Qp h_hess
    (h_grad 0) (fun t => by positivity) hρ (fun t => ?_) (fun t => ?_) ?_ ?_
  · change 1 / 4 * (1 / ((t : ℝ) + 1)) * (1 : ℝ) ^ 2 ≤ 1 / 4
    linarith [h_le t]
  · change 1 / 4 * (1 / ((t : ℝ) + 1)) * 1 ≤ 2
    linarith [h_le t]
  · simp only [← Finset.mul_sum]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num)
  · simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)

/-- **Two-Coordinate Layers Always Tie**: both coordinates are equally far from their mean,
so for `Q_p > 0` the filter keeps neither. -/
theorem pair_layer_filtered_eq_zero (g : W (Fin 2)) {Qp : ℝ} (hQ : 0 < Qp) :
    percentileFilteredGradient g (fun _ => ()) Qp = 0 := by
  have h_mean : blockMean g (fun _ => ()) () = (g 0 + g 1) / 2 := by
    rw [blockMean_const, vectorMean]
    change (∑ i, g i) / ((Fintype.card (Fin 2) : ℕ) : ℝ) = _
    rw [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat]
  have h_dev (i : Fin 2) : absDev g (fun _ => ()) i = |g 0 - g 1| / 2 := by
    change |g i - blockMean g (fun _ => ()) ()| = _
    rw [h_mean, ← abs_two (α := ℝ), ← abs_div, abs_two]
    fin_cases i
    · congr 1
      change g 0 - _ = _
      ring
    · rw [← abs_neg]
      congr 1
      change -(g 1 - _) = _
      ring
  ext i
  have h_mask := percentile_mask_eq_zero_of_constant_fiber g (fun _ => ()) hQ i
    (fun k _ => (h_dev k).trans (h_dev i).symm)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  change g i * (WithLp.equiv 2 (Fin 2 → ℝ) (percentileTailMask g _ Qp)) i = 0
  rw [h_mask, mul_zero]

/-- The hypotheses of the implicit-penalty theorem are satisfiable: at a point with no ties
inside a layer the filter's mask is locally constant. -/
example (L : TwiceDifferentiable (Fin 3)) (w : W (Fin 3)) (Qp : ℝ)
    (h_ties : ∀ i k, k ≠ i → absDev (gradient L.toFun w) (fun _ => ()) k ≠
      absDev (gradient L.toFun w) (fun _ => ()) i)
    (h_ne : ‖percentileFilteredGradient (gradient L.toFun w) (fun _ => ()) Qp‖ ≠ 0) :
    HasDerivAt
      (fun ρ => gradient L.toFun (w + zsharpPerturbation L.toFun w (fun _ => ()) ρ Qp))
      (gradient (fun v => ‖percentileFilteredGradient (gradient L.toFun v)
        (fun _ => ()) Qp‖) w) 0 :=
  hasDerivAt_zsharp_gradient L w (fun _ => ()) Qp (fun i k _ => h_ties i k) h_ne

end LeanSharp.Tests
