/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.Dynamics.FloorNecessity

/-!
# Non-Convergence with a Filter That Changes Every Step

The cycle in `FloorNecessity` starts where the filter removes only a zero coordinate, so
ZSharp takes the steps of SAM there. This module adds a small nonzero third coordinate. The
filter removes it at every step, so the ascent step always differs from the one of SAM.
The first two coordinates still cycle, and the iterates stay away from the optimum.

## Main theorems

* `norm_cycleDirection_le_add`: the third coordinate only increases the norm.
* `zsharpStep_cycleDirection_add`: the update acts separately on the two directions.
* `zsharpPerturbation_ne_samPerturbation`: the filter changes the ascent step.
* `exists_filtered_nonconvergence`: the iterates never come closer than $\eta\rho/(2 - \eta)$.
-/

namespace LeanSharp

/-- A component along `cycleAxis` only increases the norm. -/
theorem norm_cycleDirection_le_add (c b : ℝ) :
    ‖c • cycleDirection‖ ≤ ‖c • cycleDirection + b • cycleAxis‖ := by
  have h_inner : inner ℝ (c • cycleDirection) (b • cycleAxis) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change b * 0 * (c * 1) + b * 0 * (c * (-1)) + b * 1 * (c * 0) = 0
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_add_sq_real, h_inner, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma gradient_half (v : W (Fin 3)) : gradient (halfSquare (Fin 3)).toFun v = v :=
  gradient_halfSquare v

private lemma norm_ne_zero_of_gap {b c : ℝ} (hb : 4 * |b| < |c|) :
    ‖c • cycleDirection‖ ≠ 0 := by
  have hc : c ≠ 0 := abs_pos.mp (lt_of_le_of_lt (by positivity) hb)
  rw [norm_smul, norm_cycleDirection]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hc) (by positivity)

/-- **Separate Dynamics**: when the third coordinate `b` is small, the update multiplies it
by `1 - η` and acts on the rest as in `zsharpStep_cycleDirection`. -/
theorem zsharpStep_cycleDirection_add {b c : ℝ} (hb : 4 * |b| < |c|) (η ρ : ℝ) (t : ℕ) :
    zsharpStep (halfSquare (Fin 3)).toFun (c • cycleDirection + b • cycleAxis) (fun _ => η) t
        (fun _ => ()) ρ (1 / 3) =
      ((1 - η - η * ρ / ‖c • cycleDirection‖) * c) • cycleDirection +
        ((1 - η) * b) • cycleAxis := by
  simp only [zsharpStep, zsharpPerturbation, gradient_half, filtered_cycleDirection_add hb,
    if_neg (norm_ne_zero_of_gap hb)]
  module

/-- **The Filter Changes the Step**: with a nonzero third coordinate, the ascent steps of
ZSharp and SAM differ. -/
theorem zsharpPerturbation_ne_samPerturbation {b c ρ : ℝ} (hb : 4 * |b| < |c|) (hb0 : b ≠ 0)
    (hρ : 0 < ρ) :
    zsharpPerturbation (halfSquare (Fin 3)).toFun (c • cycleDirection + b • cycleAxis)
        (fun _ => ()) ρ (1 / 3) ≠
      samPerturbation (halfSquare (Fin 3)).toFun (c • cycleDirection + b • cycleAxis) ρ := by
  have h_pos : 0 < ‖c • cycleDirection + b • cycleAxis‖ :=
    ((norm_nonneg _).lt_of_ne (norm_ne_zero_of_gap hb).symm).trans_le
      (norm_cycleDirection_le_add c b)
  intro h_eq
  simp only [zsharpPerturbation, samPerturbation, gradient_half,
    filtered_cycleDirection_add hb, if_neg (norm_ne_zero_of_gap hb), if_neg h_pos.ne'] at h_eq
  have h_coord := congrArg (fun v : W (Fin 3) => v 2) h_eq
  change ρ / _ * (c * 0) = ρ / _ * (c * 0 + b * 1) at h_coord
  rw [mul_zero, mul_zero, zero_add, mul_one] at h_coord
  exact mul_ne_zero (div_ne_zero hρ.ne' h_pos.ne') hb0 h_coord.symm

/-- **Non-Convergence with an Active Filter**: for every constant learning rate `0 < η < 2`
other than `1` and every radius `ρ > 0` there is a starting point from which every ascent
step of ZSharp on `halfSquare` differs from the one of SAM, and yet the iterates never come
closer to the optimum `0` than `η * ρ / (2 - η)`. -/
theorem exists_filtered_nonconvergence {η ρ : ℝ} (hη : 0 < η) (hη2 : η < 2) (hη1 : η ≠ 1)
    (hρ : 0 < ρ) :
    ∃ w0 : W (Fin 3), ∀ t,
      let w := zsharpSequence (halfSquare (Fin 3)).toFun w0 (fun _ => η) (fun _ => ()) ρ (1 / 3) t
      zsharpPerturbation (halfSquare (Fin 3)).toFun w (fun _ => ()) ρ (1 / 3) ≠
          samPerturbation (halfSquare (Fin 3)).toFun w ρ ∧
        η * ρ / (2 - η) ≤ ‖w‖ := by
  have h_den : 0 < 2 - η := by linarith
  have h_sqrt : 0 < √(2 : ℝ) := by positivity
  set r := η * ρ / (2 - η) / √2 with hr
  have hr_pos : 0 < r := by positivity
  have h_abs (t : ℕ) : |(-1 : ℝ) ^ t * r| = r := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hr_pos]
  have h_size (t : ℕ) : ‖((-1 : ℝ) ^ t * r) • cycleDirection‖ = η * ρ / (2 - η) := by
    rw [norm_smul, Real.norm_eq_abs, h_abs, norm_cycleDirection, hr]
    field_simp
  have h_gap (t : ℕ) : 4 * |(1 - η) ^ t * (r / 8)| < |(-1 : ℝ) ^ t * r| := by
    have h_pow : |1 - η| ^ t ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [h_abs, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < r / 8)]
    linarith [mul_le_mul_of_nonneg_right h_pow (by positivity : 0 ≤ r / 8)]
  have h_seq (t : ℕ) : zsharpSequence (halfSquare (Fin 3)).toFun
      (r • cycleDirection + (r / 8) • cycleAxis) (fun _ => η) (fun _ => ()) ρ (1 / 3) t =
      ((-1) ^ t * r) • cycleDirection + ((1 - η) ^ t * (r / 8)) • cycleAxis := by
    induction t with
    | zero => rw [zsharpSequence, pow_zero, pow_zero, one_mul, one_mul]
    | succ t ih =>
      have h_factor : 1 - η - η * ρ / (η * ρ / (2 - η)) = -1 := by
        field_simp
        ring
      rw [zsharpSequence, ih, zsharpStep_cycleDirection_add (h_gap t), h_size, h_factor,
        pow_succ, pow_succ]
      congr 2 <;> ring
  refine ⟨r • cycleDirection + (r / 8) • cycleAxis, fun t => ?_⟩
  rw [h_seq]
  exact ⟨zsharpPerturbation_ne_samPerturbation (h_gap t)
      (mul_ne_zero (pow_ne_zero t (sub_ne_zero.mpr hη1.symm)) (by positivity)) hρ,
    (h_size t).ge.trans (norm_cycleDirection_le_add _ _)⟩

end LeanSharp
