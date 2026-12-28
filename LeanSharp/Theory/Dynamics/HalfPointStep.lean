/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.Dynamics.FloorNecessity
import Mathlib.Analysis.PSeries

/-!
# The Update Analysed in the Paper's Theorem 4

Theorem 4 of arXiv:2505.02369 (version 6) is stated for the update
$w_{t+1/2} = w_t + r\,\nabla L(w_t)_\Omega$,
$w_{t+1} = w_{t+1/2} - \eta\,\nabla L(w_{t+1/2})$, which descends from the perturbed point.
The algorithm, and the paper's proof, descend from $w_t$. This module shows that the
difference matters: for the update as stated the bounds of Theorem 4 and Corollary 5 fail
on $\|w\|^2/2$ with the exact gradient, where the variance is zero.

## Main definitions

* `halfPointSequence`: the iterates of the update as stated in Theorem 4.

## Main theorems

* `halfPointSequence_eq`: on multiples of `cycleDirection` a step multiplies by
  `(1 - η) * (1 + r)`.
* `norm_le_norm_halfPointSequence`: if these factors are at least one, the iterates never
  come closer to the optimum.
* `half_point_rate_fails`: the bound of Theorem 4 fails for every `T`.
* `half_point_diminishing_fails`: the conclusion of Corollary 5 fails.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- The iterates of the update as stated in Theorem 4 of the paper, with the exact
gradient: an ascent of `r t` times the filtered gradient, then a descent from the perturbed
point. -/
noncomputable def halfPointSequence (L : W ι → ℝ) (w0 : W ι) (η r : ℕ → ℝ) (π : ι → Λ)
    (Qp : ℝ) : ℕ → W ι
  | 0 => w0
  | t + 1 =>
    let w := halfPointSequence L w0 η r π Qp t
    let w_half := w + r t • percentileFilteredGradient (gradient L w) π Qp
    w_half - η t • gradient L w_half

/-- **Scalar Dynamics**: from `cycleDirection`, the iterates on `halfSquare` are multiplied
by `(1 - η t) * (1 + r t)` at each step. -/
theorem halfPointSequence_eq (η r : ℕ → ℝ) (T : ℕ) :
    halfPointSequence (halfSquare (Fin 3)).toFun cycleDirection η r (fun _ => ()) (1 / 3) T =
      (∏ t ∈ Finset.range T, (1 - η t) * (1 + r t)) • cycleDirection := by
  have h_grad (v : W (Fin 3)) : gradient (halfSquare (Fin 3)).toFun v = v :=
    gradient_halfSquare v
  have h_filter (c : ℝ) : percentileFilteredGradient (c • cycleDirection) (fun _ => ())
      (1 / 3) = c • cycleDirection := by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul]
      refine norm_le_zero_iff.mp ((norm_percentile_filtered_gradient_le _ _ _).trans ?_)
      rw [norm_zero]
    · exact filtered_cycleDirection hc
  induction T with
  | zero => rw [halfPointSequence, Finset.prod_range_zero, one_smul]
  | succ T ih =>
    simp only [halfPointSequence, ih, h_grad, h_filter, Finset.prod_range_succ]
    module

/-- **No Progress**: if every factor `(1 - η t) * (1 + r t)` is at least one, the iterates
stay at least as far from the optimum `0` as the starting point. -/
theorem norm_le_norm_halfPointSequence {η r : ℕ → ℝ}
    (h : ∀ t, 1 ≤ (1 - η t) * (1 + r t)) (T : ℕ) :
    ‖cycleDirection‖ ≤ ‖halfPointSequence (halfSquare (Fin 3)).toFun cycleDirection η r
      (fun _ => ()) (1 / 3) T‖ := by
  have h_prod : 1 ≤ ∏ t ∈ Finset.range T, (1 - η t) * (1 + r t) :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun t _ => h t
  rw [halfPointSequence_eq, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h_prod)]
  exact le_mul_of_one_le_left (norm_nonneg _) h_prod

private lemma norm_cycleDirection_pos : 0 < ‖cycleDirection‖ := by
  refine norm_pos_iff.mpr fun h => one_ne_zero (α := ℝ) ?_
  exact congrArg (fun v : W (Fin 3) => v 0) h

/-- **Theorem 4 Fails as Stated**: `halfSquare` is `1`-smooth, and `η = 1/4`, `r = 1/2`
satisfy the paper's conditions `η ≤ 1/(4β)` and `β² r² ≤ 1/4`. With the exact gradient the
variance terms are zero, yet for every horizon the average squared gradient norm exceeds
the claimed bound `4 / (T * η) * (L w₀ - L w_T)`. -/
theorem half_point_rate_fails (T : ℕ) (hT : 0 < T) :
    let L := (halfSquare (Fin 3)).toFun
    let w := halfPointSequence L cycleDirection (fun _ => 1 / 4) (fun _ => 1 / 2)
      (fun _ => ()) (1 / 3)
    4 / ((T : ℝ) * (1 / 4)) * (L (w 0) - L (w T)) <
      1 / (T : ℝ) * ∑ t ∈ Finset.range T, ‖gradient L (w t)‖ ^ 2 := by
  intro L w
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h_far (t : ℕ) : ‖cycleDirection‖ ^ 2 ≤ ‖w t‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_norm_halfPointSequence (fun _ => by norm_num) t) 2
  have h_left : 4 / ((T : ℝ) * (1 / 4)) * (L (w 0) - L (w T)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    change ‖cycleDirection‖ ^ 2 / 2 - ‖w T‖ ^ 2 / 2 ≤ 0
    linarith [h_far T]
  refine h_left.trans_lt (mul_pos (by positivity) (Finset.sum_pos (fun t _ => ?_)
    (Finset.nonempty_range_iff.mpr hT.ne')))
  rw [show gradient L (w t) = w t from gradient_halfSquare (w t)]
  exact (pow_pos norm_cycleDirection_pos 2).trans_le (h_far t)

/-- **Corollary 5 Fails as Stated**: there are learning rates and radii that satisfy every
condition of Corollary 5 with `β = 1`, for which the gradient norm on `halfSquare` stays
above a positive constant. Its lower limit is therefore not zero. -/
theorem half_point_diminishing_fails :
    ∃ η r : ℕ → ℝ, (∀ t, 0 < η t ∧ η t ≤ 1 / 4) ∧ (∀ t, 0 < r t ∧ r t ^ 2 ≤ 1 / 4) ∧
      ¬ Summable η ∧ (Summable fun t => η t ^ 2) ∧ (Summable fun t => η t * r t ^ 2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, δ ≤ ‖gradient (halfSquare (Fin 3)).toFun
        (halfPointSequence (halfSquare (Fin 3)).toFun cycleDirection η r (fun _ => ())
          (1 / 3) t)‖ := by
  have h_pos (t : ℕ) : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h_inv (t : ℕ) : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (h_pos t)]
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have h_root (t : ℕ) : √(1 / ((t : ℝ) + 1)) ^ 2 = 1 / ((t : ℝ) + 1) :=
    Real.sq_sqrt (one_div_nonneg.mpr (h_pos t).le)
  have h_squares : Summable fun t : ℕ => (1 / ((t : ℝ) + 1)) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h.congr fun t => ?_
    rw [Nat.cast_add, Nat.cast_one, one_div_pow]
  refine ⟨fun t => 1 / 4 * (1 / ((t : ℝ) + 1)), fun t => 1 / 2 * √(1 / ((t : ℝ) + 1)),
    fun t => ⟨by positivity, by linarith [h_inv t]⟩, fun t => ⟨by positivity, ?_⟩, ?_, ?_, ?_,
    ‖cycleDirection‖, norm_cycleDirection_pos, fun t => ?_⟩
  · rw [mul_pow, h_root]
    linarith [h_inv t]
  · rw [summable_mul_left_iff (by norm_num)]
    simpa only [Nat.cast_add, Nat.cast_one] using
      mt (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp
        Real.not_summable_one_div_natCast
  · refine (h_squares.mul_left (1 / 16)).congr fun t => ?_
    ring
  · refine (h_squares.mul_left (1 / 16)).congr fun t => ?_
    rw [mul_pow, h_root]
    ring
  · rw [show gradient (halfSquare (Fin 3)).toFun _ = _ from gradient_halfSquare _]
    refine norm_le_norm_halfPointSequence (fun k => ?_) t
    have h_nonneg := Real.sqrt_nonneg (1 / ((k : ℝ) + 1))
    have h_le : √(1 / ((k : ℝ) + 1)) ≤ 1 := Real.sqrt_le_one.mpr (h_inv k)
    have h_x := h_root k
    set x := √(1 / ((k : ℝ) + 1))
    rw [← h_x]
    have h_sq : 0 ≤ x * (1 - x) := mul_nonneg h_nonneg (by linarith)
    have h_cube : 0 ≤ x ^ 2 * (1 - x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith

end LeanSharp
