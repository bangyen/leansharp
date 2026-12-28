/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.OpposedSamples
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# A Fixed Radius Keeps Minibatch ZSharp Away From the Optimum

With the full gradient, ZSharp converges exactly on quadratics at a fixed radius once the
learning rate decays (`zsharp_tendsto_quadratic`). Sampling destroys this. On the two
quadratic losses of `OpposedSamples` the bias of the mean update keeps the iterates away
from the optimum under every learning-rate schedule with divergent sum.

## Main definitions

* `sampledMean`: the expectation of a function of the iterate when each step draws one of
  the two samples with probability one half.

## Main theorems

* `not_tendsto_minibatch_fixed_radius`: the mean squared distance to the optimum does not
  tend to zero.
-/

namespace LeanSharp

open Filter

/-- The expectation of `f` at the iterate after `t` minibatch ZSharp steps from `w0`, where
every step draws one of the two samples independently with probability one half. -/
noncomputable def sampledMean (w0 : W (Fin 3)) (η : ℕ → ℝ) (ρ : ℝ) :
    ℕ → (W (Fin 3) → ℝ) → ℝ
  | 0, f => f w0
  | t + 1, f => sampledMean w0 η ρ t fun w =>
      (f (zsharpMinibatchStep (sampleGradient true) w (η t) ρ (fun _ => ()) (1 / 3)) +
        f (zsharpMinibatchStep (sampleGradient false) w (η t) ρ (fun _ => ()) (1 / 3))) / 2

/-- `sampledMean` is monotone for functions compared on the line only. -/
private lemma sampledMean_mono (c₀ : ℝ) {η : ℕ → ℝ} {ρ : ℝ} (hη : ∀ t, 0 ≤ η t)
    (hρ : 0 < ρ) (t : ℕ) : ∀ {f g : W (Fin 3) → ℝ},
    (∀ c : ℝ, f (c • cycleDirection) ≤ g (c • cycleDirection)) →
      sampledMean (c₀ • cycleDirection) η ρ t f ≤
        sampledMean (c₀ • cycleDirection) η ρ t g := by
  induction t with
  | zero => exact fun h => h c₀
  | succ t ih =>
    refine fun h => ih fun c => ?_
    obtain ⟨c₁, c₂, h₁, h₂, -⟩ := average_drift_ge c (hη t) hρ
    rw [h₁, h₂]
    linarith [h c₁, h c₂]

/-- `sampledMean` is affine. -/
private lemma sampledMean_affine (w0 : W (Fin 3)) (η : ℕ → ℝ) (ρ a b k : ℝ) (t : ℕ) :
    ∀ f g : W (Fin 3) → ℝ, sampledMean w0 η ρ t (fun w => a * f w + b * g w + k) =
      a * sampledMean w0 η ρ t f + b * sampledMean w0 η ρ t g + k := by
  induction t with
  | zero => exact fun f g => rfl
  | succ t ih =>
    intro f g
    simp only [sampledMean, ← ih]
    congr 1
    funext w
    ring

/-- **No Convergence at a Fixed Radius**: start anywhere on the line and use any
nonnegative learning rates with divergent sum. With a fixed radius `ρ > 0`, the mean squared
distance of minibatch ZSharp to the optimum `0` does not tend to zero. -/
theorem not_tendsto_minibatch_fixed_radius (c₀ : ℝ) {η : ℕ → ℝ} {ρ : ℝ}
    (hη : ∀ t, 0 ≤ η t) (hρ : 0 < ρ)
    (h_sum : Tendsto (fun T => ∑ t ∈ Finset.range T, η t) atTop atTop) :
    ¬ Tendsto (fun t => sampledMean (c₀ • cycleDirection) η ρ t fun w => ‖w‖ ^ 2)
      atTop (nhds 0) := by
  intro h_lim
  set E := sampledMean (c₀ • cycleDirection) η ρ
  set r := ρ / √2 with hr
  have hr_pos : 0 < r := by positivity
  set C := 4 / r + 27 * ρ with hC
  have hC_pos : 0 < C := by positivity
  have h_coord (c : ℝ) : (c • cycleDirection) 0 = c := mul_one c
  have h_sq (c : ℝ) : c ^ 2 ≤ ‖c • cycleDirection‖ ^ 2 := by
    have h := PiLp.norm_apply_le (c • cycleDirection) 0
    rw [h_coord, Real.norm_eq_abs] at h
    rw [← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg c) h 2
  have h_step (t : ℕ) : E (t + 1) (fun w => w 0) ≤
      E t (fun w => w 0) + η t * C * E t (fun w => ‖w‖ ^ 2) + -(η t * (3 / 4 * r)) := by
    rw [← one_mul (E t fun w => w 0), ← sampledMean_affine]
    refine sampledMean_mono c₀ hη hρ t fun c => ?_
    obtain ⟨c₁, c₂, h₁, h₂, h_drift⟩ := average_drift_ge c (hη t) hρ
    rw [h₁, h₂]
    change ((c₁ • cycleDirection) 0 + (c₂ • cycleDirection) 0) / 2 ≤
      1 * (c • cycleDirection) 0 + _ + _
    rw [h_coord, h_coord, h_coord]
    have h_young : -(r / 4) - 4 / r * c ^ 2 ≤ 2 * c := by
      have h_square : r / 4 + 2 * c + 4 / r * c ^ 2 = (r / 2 + 2 * c) ^ 2 / r := by
        field_simp
        ring
      linarith [div_nonneg (sq_nonneg (r / 2 + 2 * c)) hr_pos.le]
    have h_main : 3 / 4 * r - C * ‖c • cycleDirection‖ ^ 2 ≤
        2 * c + r - 27 * ρ * c ^ 2 := by
      have h_mul := mul_le_mul_of_nonneg_left (h_sq c) hC_pos.le
      rw [hC, add_mul] at h_mul
      linarith
    linarith [mul_le_mul_of_nonneg_left h_main (hη t)]
  have h_small : ∀ᶠ t in atTop, E t (fun w => ‖w‖ ^ 2) < min 1 (r / (4 * C)) :=
    h_lim.eventually_lt_const (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_small
  have h_down (T : ℕ) (hT : N ≤ T) : E T (fun w => w 0) ≤
      E N (fun w => w 0) - r / 2 * (∑ t ∈ Finset.range T, η t - ∑ t ∈ Finset.range N, η t) := by
    induction T, hT using Nat.le_induction with
    | base => rw [sub_self, mul_zero, sub_zero]
    | succ T hT ih =>
      have h_bound : C * E T (fun w => ‖w‖ ^ 2) ≤ r / 4 := by
        have h := mul_le_mul_of_nonneg_left ((hN T hT).le.trans (min_le_right _ _)) hC_pos.le
        refine h.trans (le_of_eq ?_)
        field_simp
      rw [Finset.sum_range_succ]
      linarith [h_step T, mul_le_mul_of_nonneg_left h_bound (hη T)]
  have h_below (T : ℕ) (hT : N ≤ T) : -2 ≤ E T (fun w => w 0) := by
    have h := sampledMean_mono c₀ hη hρ T (f := fun w => (-1) * ‖w‖ ^ 2 + 0 * ‖w‖ ^ 2 + -1)
      (g := fun w => w 0) fun c => by
        change -1 * ‖c • cycleDirection‖ ^ 2 + 0 * ‖c • cycleDirection‖ ^ 2 + -1 ≤
          (c • cycleDirection) 0
        rw [h_coord]
        linarith [h_sq c, sq_nonneg (c + 1), sq_nonneg c]
    rw [sampledMean_affine] at h
    linarith [(hN T hT).trans_le (min_le_left _ _)]
  obtain ⟨T, hT, h_large⟩ := ((eventually_ge_atTop N).and (h_sum.eventually_gt_atTop
    (∑ t ∈ Finset.range N, η t + 2 / r * (E N (fun w => w 0) + 2)))).exists
  have h_scaled := mul_lt_mul_of_pos_left (sub_pos.mpr h_large) (half_pos hr_pos)
  have h_cancel : r / 2 * (2 / r * (E N (fun w => w 0) + 2)) = E N (fun w => w 0) + 2 := by
    field_simp
  linarith [h_down T hT, h_below T hT]

end LeanSharp
