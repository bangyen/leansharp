/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/

import LeanSharp.Examples.QuadraticBowl
import LeanSharp.Theory.Dynamics.AlignmentObstruction
import LeanSharp.Theory.Dynamics.Convergence
import LeanSharp.Theory.Dynamics.Schedulers

/-!
# Schedule Convergence Tests

This module exists to verify that `zsharp_convergence` applies to a concrete loss under a
cosine decay schedule, with every hypothesis on the loss discharged.

## Definitions

* `toyModel`: The quadratic bowl as a `ZSharpModel`.

## Theorems

* `toy_cosine_convergence`: Convergence on the quadratic bowl under cosine decay.
-/

namespace LeanSharp.Tests

open LeanSharp.QuadraticBowl

/-- The quadratic bowl with its minimum at the origin. A 2-D toy landscape is a single
layer, so the partition is constant. -/
noncomputable def toyModel (ρ Qp : ℝ) (hρ : 0 ≤ ρ) : ZSharpModel (Fin 2) Unit where
  L := toyLossBundled
  w_star := 0
  ρ := ρ
  Qp := Qp
  π := fun _ => ()
  radius_nonneg := hρ
  critical := by
    change gradient toyLoss 0 = 0
    rw [gradient_toy_eq]
    ext i
    norm_num [exactGradientToy, WithLp.equiv_apply, WithLp.equiv_symm_apply]

/-- **Schedule Convergence Verification**: on the quadratic bowl, ZSharp with cosine decay
from `η0 ≤ 1/8` converges to the error-floor neighbourhood from any starting point. The
schedule reaches zero at the horizon, which the theorem permits. -/
theorem toy_cosine_convergence (T : ℕ) (hT : 0 < T) (η0 ρ Qp : ℝ) (hρ : 0 ≤ ρ)
    (h_nonneg : 0 ≤ η0) (h_le : η0 ≤ 1 / 8) (w0 : W (Fin 2)) (n : ℕ) :
    ‖zsharpSequence toyLoss w0 (cosineDecaySchedule η0 0 T) (fun _ => ()) ρ Qp n - 0‖ ^ 2 ≤
      (∏ t ∈ Finset.range n, (1 - cosineDecaySchedule η0 0 T t * 2)) * ‖w0 - 0‖ ^ 2 +
        zsharpErrorFloor 2 2 ρ := by
  have h_anti := cosine_decay_antitone η0 0 T h_nonneg
  refine zsharp_convergence (toyModel ρ Qp hρ) (cosineDecaySchedule η0 0 T)
    (fun t => ?_) (fun t => ?_) (le_refl (2 : ℝ)) w0 n
  · have h_end := h_anti (le_max_left t T)
    rwa [cosine_decay_schedule_of_ge η0 0 T _ (le_max_right t T)] at h_end
  · have h_start := h_anti (Nat.zero_le t)
    rw [cosine_decay_zero η0 0 T hT] at h_start
    change cosineDecaySchedule η0 0 T t * (2 : ℝ) ^ 2 ≤ 2 / 4
    linarith

/-- The pointwise alignment condition fails on the quadratic bowl for every positive
radius, so it cannot serve as a convergence hypothesis. -/
example (ρ Qp : ℝ) (hρ : 0 < ρ) :
    ¬ ∀ w : W (Fin 2), AlignmentCondition w 0
      (gradient toyLoss (w + zsharpPerturbation toyLoss w (fun _ => ()) ρ Qp)) 2 2 :=
  not_forall_alignment_of_pos_radius toyLossBundled 0 (fun _ => ()) ρ Qp hρ

end LeanSharp.Tests
