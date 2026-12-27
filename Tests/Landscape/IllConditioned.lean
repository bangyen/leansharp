/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Examples.IllConditioned
import LeanSharp.Theory.Dynamics.Convergence

/-!
# Ill-Conditioned Landscape Tests

This module exists to validate that `zsharp_convergence_constant` applies to the
ill-conditioned landscape with explicit numerical constants.

## Definitions

* `advancedModel`: The ill-conditioned loss as a `ZSharpModel`.

## Theorems

* `advanced_constant_convergence`: Convergence with every hypothesis discharged.
-/

namespace LeanSharp.Tests

open LeanSharp.IllConditioned

/-- The ill-conditioned loss with its minimum at the origin, perturbation radius `1/20`
and the percentile threshold `Q_p = 19/20`. -/
noncomputable def advancedModel : ZSharpModel (Fin 2) Unit where
  L := advancedLossBundled
  w_star := 0
  ρ := 1 / 20
  Qp := 19 / 20
  π := fun _ => ()
  radius_nonneg := by norm_num
  critical := by
    change gradient advancedLoss 0 = 0
    rw [gradient_advanced_eq]
    ext i
    norm_num [exactGradientAdvanced, WithLp.equiv_symm_apply]

/-- **Fully Instantiated Convergence**: with `L = 20`, `μ = 2` and `η = 1/800`, the squared
distance contracts by `399/400` per step up to an explicit floor, from any start. -/
theorem advanced_constant_convergence (w0 : W (Fin 2)) (T : ℕ) :
    ‖zsharpSequence advancedLoss w0 (fun _ => 1 / 800) (fun _ => ()) (1 / 20) (19 / 20) T
        - 0‖ ^ 2 ≤
      (1 - 1 / 800 * 2) ^ T * ‖w0 - 0‖ ^ 2 + zsharpErrorFloor 20 2 (1 / 20) := by
  refine zsharp_convergence_constant advancedModel (1 / 800) (by norm_num) ?_ ?_ w0 T
  · change (1 / 800 : ℝ) * 20 ^ 2 ≤ 2 / 4
    norm_num
  · change (2 : ℝ) ≤ 20
    norm_num

end LeanSharp.Tests
