/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Theory.Dynamics.AlignmentObstruction
import LeanSharp.Theory.SparseSignal.Recovery

/-!
# The Neighbourhood in the Convergence Theorem Is Necessary

`zsharp_convergence` reaches the optimum only up to a multiple of the radius `ρ`. This
module shows that this is how ZSharp behaves and not a weakness of the proof. The optimum
is the only fixed point of the update on a strongly convex loss, but on the simplest
quadratic a constant learning rate has a cycle of length two at distance
$\eta\rho/(2 - \eta)$ from it. The filter removes only a zero
coordinate along the cycle; `FilteredCycle` treats a filter that changes every step.

## Main definitions

* `halfSquare`: the loss $\|w\|^2/2$ as a strongly convex objective.
* `cycleDirection`: the direction $(1, -1, 0)$ of the cycle.
* `cycleAxis`: the direction $(0, 0, 1)$ orthogonal to it.

## Main theorems

* `zsharpStep_eq_self_iff`: the only fixed point is the optimum.
* `gradient_halfSquare`: the gradient of `halfSquare` at `w` is `w`.
* `filtered_cycleDirection_add`: the filter removes a small third coordinate.
* `filtered_cycleDirection`: the filter keeps multiples of the direction unchanged.
* `norm_cycleDirection`: the direction has norm $\sqrt2$.
* `zsharpStep_cycleDirection`: the update acts on those multiples by a scalar.
* `exists_zsharp_two_cycle`: the iterates stay at distance $\eta\rho/(2 - \eta)$ forever.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- **Unique Fixed Point**: on a strongly convex loss a ZSharp step with a positive
learning rate leaves `w` in place exactly when `w` is the critical point. -/
theorem zsharpStep_eq_self_iff (L : StronglyConvexObjective ι) (w w_star : W ι)
    (η : ℕ → ℝ) (t : ℕ) (π : ι → Λ) (ρ Qp : ℝ) (hη : 0 < η t) (hρ : 0 ≤ ρ)
    (h_crit : gradient L.toFun w_star = 0) :
    zsharpStep L.toFun w η t π ρ Qp = w ↔ w = w_star := by
  have hμ : 0 < L.μ := L.strongly_convex.1
  constructor
  · intro h_fix
    have h_zero : gradient L.toFun (w + zsharpPerturbation L.toFun w π ρ Qp) = 0 := by
      rw [zsharpStep, sub_eq_self] at h_fix
      exact (smul_eq_zero.mp h_fix).resolve_left hη.ne'
    have h_grad : gradient L.toFun w = 0 := by
      by_contra h_ne
      rcases hρ.eq_or_lt with h_rad | h_rad
      · have h_norm := norm_zsharpPerturbation_le L.toFun w π ρ Qp hρ
        rw [← h_rad] at h_norm h_zero
        rw [norm_le_zero_iff.mp h_norm, add_zero] at h_zero
        exact h_ne h_zero
      · obtain ⟨h_norm, h_inner⟩ := zsharpPerturbation_spec L.toFun w π ρ Qp h_rad h_ne
        have h_mono := gradient_strongly_monotone L.strongly_convex w
          (w + zsharpPerturbation L.toFun w π ρ Qp)
        rw [h_zero, zero_sub, add_sub_cancel_left, inner_neg_left, h_norm] at h_mono
        linarith [mul_pos hμ (pow_pos h_rad 2)]
    have h_mono := gradient_strongly_monotone L.strongly_convex w_star w
    rw [h_grad, h_crit, sub_zero, inner_zero_left] at h_mono
    have h_sq : ‖w - w_star‖ ^ 2 ≤ 0 := by
      by_contra h
      linarith [mul_pos hμ (not_le.mp h)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (h_sq.antisymm (sq_nonneg _))))
  · rintro rfl
    have h_pert : zsharpPerturbation L.toFun w π ρ Qp = 0 := by
      have h_filtered : ‖percentileFilteredGradient (gradient L.toFun w) π Qp‖ = 0 := by
        refine le_antisymm ((norm_percentile_filtered_gradient_le _ π Qp).trans ?_)
          (norm_nonneg _)
        rw [h_crit, norm_zero]
      rw [zsharpPerturbation_eq_samPerturbation_of_filtered_zero _ _ _ _ _ h_filtered]
      simp only [samPerturbation, h_crit, norm_zero, if_true]
    rw [zsharpStep, h_pert, add_zero, h_crit, smul_zero, sub_zero]

/-- The gradient of $\|w\|^2/2$ is `w`. -/
theorem gradient_halfSquare (w : W ι) : gradient (fun v => ‖v‖ ^ 2 / 2) w = w := by
  have h_deriv : HasFDerivAt (fun v : W ι => ‖v‖ ^ 2 / 2) (innerSL ℝ w) w := by
    have h := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.mul_const (1 / 2 : ℝ)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => div_eq_mul_one_div _ _)
    ext x
    change (1 / 2 : ℝ) * (2 • inner ℝ w x) = inner ℝ w x
    rw [two_nsmul]
    ring
  unfold gradient
  rw [h_deriv.fderiv]
  exact (InnerProductSpace.toDual ℝ (W ι)).symm_apply_apply w

/-- The loss $\|w\|^2/2$, with smoothness and strong convexity constants one. -/
noncomputable def halfSquare (ι : Type*) [Fintype ι] : StronglyConvexObjective ι where
  toFun v := ‖v‖ ^ 2 / 2
  smoothness := 1
  differentiable := by
    intro w
    have h_sq : DifferentiableAt ℝ (fun v : W ι => ‖v‖ ^ 2) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt.differentiableAt
    simpa only [div_eq_mul_inv] using h_sq.mul_const (2 : ℝ)⁻¹
  lipschitz := by
    rw [show gradient (fun v : W ι => ‖v‖ ^ 2 / 2) = id from funext gradient_halfSquare]
    exact LipschitzWith.id
  μ := 1
  strongly_convex := by
    refine ⟨one_pos, fun w v => ?_⟩
    have h_sq := norm_add_sq_real w (v - w)
    rw [add_sub_cancel] at h_sq
    rw [gradient_halfSquare]
    linarith

/-- The direction $(1, -1, 0)$. -/
noncomputable def cycleDirection : W (Fin 3) := WithLp.toLp 2 ![1, -1, 0]

/-- The third coordinate axis $(0, 0, 1)$, orthogonal to `cycleDirection`. -/
noncomputable def cycleAxis : W (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

/-- At $Q_p = 1/3$ the filter discards the third coordinate of $(c, -c, b)$ when `b` is
small compared with `c`. -/
theorem filtered_cycleDirection_add {b c : ℝ} (hb : 4 * |b| < |c|) :
    percentileFilteredGradient (c • cycleDirection + b • cycleAxis) (fun _ => ()) (1 / 3) =
      c • cycleDirection := by
  have hc : c ≠ 0 := abs_pos.mp (lt_of_le_of_lt (by positivity) hb)
  have h_mean : blockMean (c • cycleDirection) (fun _ => ()) () = 0 := by
    rw [blockMean_const, vectorMean]
    change (∑ i, c * (![1, -1, 0] : Fin 3 → ℝ) i) / _ = 0
    rw [Fin.sum_univ_three]
    change (c * 1 + c * (-1) + c * 0) / _ = 0
    rw [show c * 1 + c * (-1) + c * 0 = (0 : ℝ) by ring, zero_div]
  have h_filter := filter_recovers_support (c • cycleDirection) (b • cycleAxis) (fun _ => ())
    (1 / 3) ({0, 1} : Finset (Fin 3)) (τ := |b|) (fun j hj => ?_) (fun i => ?_)
    (fun i hi => ?_) (fun i => ?_)
  · rw [h_filter]
    ext i
    change (c * (![1, -1, 0] : Fin 3 → ℝ) i + b * (![0, 0, 1] : Fin 3 → ℝ) i) *
      (if i ∈ ({0, 1} : Finset (Fin 3)) then 1 else 0) = c * (![1, -1, 0] : Fin 3 → ℝ) i
    fin_cases i
    · rw [if_pos (by decide), mul_one]
      change c * 1 + b * 0 = c * 1
      ring
    · rw [if_pos (by decide), mul_one]
      change c * (-1) + b * 0 = c * (-1)
      ring
    · rw [if_neg (by decide), mul_zero]
      exact (mul_zero c).symm
  · change c * (![1, -1, 0] : Fin 3 → ℝ) j = 0
    fin_cases j
    · exact absurd (by decide) hj
    · exact absurd (by decide) hj
    · exact mul_zero c
  · change |b * (![0, 0, 1] : Fin 3 → ℝ) i| ≤ |b|
    fin_cases i
    · exact (abs_eq_zero.mpr (mul_zero b)).trans_le (abs_nonneg b)
    · exact (abs_eq_zero.mpr (mul_zero b)).trans_le (abs_nonneg b)
    · exact (congrArg abs (mul_one b)).le
  · rw [h_mean, abs_zero, mul_zero, add_zero]
    change 4 * |b| < |c * (![1, -1, 0] : Fin 3 → ℝ) i|
    fin_cases i
    · exact hb.trans_eq (congrArg abs (mul_one c).symm)
    · change 4 * |b| < |c * (-1)|
      rwa [mul_neg_one, abs_neg]
    · exact absurd hi (by decide)
  · rw [fiber_const, Finset.card_univ, Fintype.card_fin,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
    decide

/-- At $Q_p = 1/3$ the filter discards only the zero coordinate, so it leaves every
nonzero multiple of `cycleDirection` unchanged. -/
theorem filtered_cycleDirection {c : ℝ} (hc : c ≠ 0) :
    percentileFilteredGradient (c • cycleDirection) (fun _ => ()) (1 / 3) =
      c • cycleDirection := by
  have h := filtered_cycleDirection_add (b := 0) (c := c)
    (by rw [abs_zero, mul_zero]; exact abs_pos.mpr hc)
  rwa [zero_smul, add_zero] at h

/-- The direction of the cycle has norm $\sqrt2$. -/
theorem norm_cycleDirection : ‖cycleDirection‖ = √2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  change ‖(1 : ℝ)‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 2
  norm_num

/-- **Scalar Dynamics**: on multiples of `cycleDirection` the ZSharp update for
`halfSquare` multiplies by `1 - η - η * ρ / ‖w‖`. -/
theorem zsharpStep_cycleDirection {c : ℝ} (hc : c ≠ 0) (η ρ : ℝ) (t : ℕ) :
    zsharpStep (halfSquare (Fin 3)).toFun (c • cycleDirection) (fun _ => η) t
        (fun _ => ()) ρ (1 / 3) =
      (1 - η - η * ρ / ‖c • cycleDirection‖) • (c • cycleDirection) := by
  have h_norm : ‖c • cycleDirection‖ ≠ 0 := by
    rw [norm_smul, norm_cycleDirection]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hc) (by positivity)
  have h_grad (v : W (Fin 3)) : gradient (halfSquare (Fin 3)).toFun v = v :=
    gradient_halfSquare v
  simp only [zsharpStep, zsharpPerturbation, h_grad, filtered_cycleDirection hc,
    if_neg h_norm]
  module

/-- **A Cycle of Length Two**: for every constant learning rate `0 < η < 2` and radius
`ρ > 0` there is a starting point from which the ZSharp iterates on `halfSquare` stay at
distance `η * ρ / (2 - η)` from the optimum `0` forever. The filter keeps a nonzero vector
there, so the fallback to SAM plays no role. -/
theorem exists_zsharp_two_cycle {η ρ : ℝ} (hη : 0 < η) (hη2 : η < 2) (hρ : 0 < ρ) :
    ∃ w0 : W (Fin 3),
      percentileFilteredGradient (gradient (halfSquare (Fin 3)).toFun w0)
        (fun _ => ()) (1 / 3) = w0 ∧
      ∀ t, ‖zsharpSequence (halfSquare (Fin 3)).toFun w0 (fun _ => η) (fun _ => ()) ρ
        (1 / 3) t‖ = η * ρ / (2 - η) := by
  have h_den : 0 < 2 - η := by linarith
  have h_sqrt : 0 < √(2 : ℝ) := by positivity
  set r := η * ρ / (2 - η) / √2 with hr
  have hr_pos : 0 < r := by positivity
  have h_norm : ‖r • cycleDirection‖ = η * ρ / (2 - η) := by
    rw [norm_smul, norm_cycleDirection, Real.norm_of_nonneg hr_pos.le, hr]
    field_simp
  refine ⟨r • cycleDirection, ?_, fun t => ?_⟩
  · rw [show gradient (halfSquare (Fin 3)).toFun (r • cycleDirection) = _ from
      gradient_halfSquare _]
    exact filtered_cycleDirection hr_pos.ne'
  have h_seq : zsharpSequence (halfSquare (Fin 3)).toFun (r • cycleDirection) (fun _ => η)
      (fun _ => ()) ρ (1 / 3) t = ((-1) ^ t * r) • cycleDirection := by
    induction t with
    | zero => rw [zsharpSequence, pow_zero, one_mul]
    | succ t ih =>
      have h_abs : |(-1 : ℝ) ^ t * r| = r := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hr_pos]
      have h_ne : (-1 : ℝ) ^ t * r ≠ 0 :=
        mul_ne_zero (pow_ne_zero t (by norm_num)) hr_pos.ne'
      have h_size : ‖((-1 : ℝ) ^ t * r) • cycleDirection‖ = η * ρ / (2 - η) := by
        rw [norm_smul, Real.norm_eq_abs, h_abs, ← h_norm, norm_smul,
          Real.norm_of_nonneg hr_pos.le]
      have h_factor : 1 - η - η * ρ / (η * ρ / (2 - η)) = -1 := by
        field_simp
        ring
      rw [zsharpSequence, ih, zsharpStep_cycleDirection h_ne, h_size, h_factor, smul_smul,
        pow_succ]
      congr 1
      ring
  rw [h_seq, mul_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h_norm]

end LeanSharp
