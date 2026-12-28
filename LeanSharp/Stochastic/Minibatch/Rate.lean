/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Descent

/-!
# Non-Convex Rate of Minibatch ZSharp

This module sums the expected descent bound into finite-horizon rates for the paper's
stochastic update on smooth non-convex losses. The result has the shape of the paper's
Theorem 4: an optimization term, a noise term proportional to the step size and a floor
from the perturbation radius. It is stated for the normalized ascent step the algorithm
uses, and its variance bound is on the raw gradient, which is what the descent follows.

## Main theorems

* `minibatch_sum_descent`: the telescoped bound under arbitrary schedules.
* `minibatch_nonconvex_rate`: the average squared gradient norm at constant parameters.
* `minibatch_nonconvex_rate_sqrt`: the $O(1/\sqrt T)$ rate up to a $6K^2\rho^2$ floor.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 : W ι}
variable {π : ι → Λ} {Qp σsq : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Telescoped Descent**: the weighted sum of expected squared gradient norms is bounded
by the initial suboptimality and the accumulated penalties. -/
theorem minibatch_sum_descent {η ρ : ℕ → ℝ}
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0 η ρ π Qp) ℱ σsq)
    (hη : ∀ t, 0 ≤ η t) (hρ : ∀ t, 0 ≤ ρ t)
    (h_tight : ∀ t, η t * (L.smoothness : ℝ) ≤ 1 / 2)
    (h_bdd : BddBelow (Set.range L.toFun)) (T : ℕ) :
    ∑ t ∈ Finset.range T, (η t / 4) *
        𝔼[fun ω => ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2] ≤
      L.toFun w0 - sInf (Set.range L.toFun) +
        ∑ t ∈ Finset.range T, minibatchPenalty L.smoothness σsq (η t) (ρ t) := by
  have h_tele : ∑ t ∈ Finset.range T, (η t / 4) *
        𝔼[fun ω => ‖gradient L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp t ω)‖ ^ 2] ≤
      L.toFun w0 - 𝔼[fun ω => L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp T ω)] +
        ∑ t ∈ Finset.range T, minibatchPenalty L.smoothness σsq (η t) (ρ t) := by
    induction T with
    | zero =>
      simp only [zsharpMinibatchSequence, integral_const, probReal_univ, one_smul,
        Finset.range_zero, Finset.sum_empty, sub_self, add_zero, le_refl]
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [minibatch_expected_descent h hη hρ h_tight T]
  have h_inf : sInf (Set.range L.toFun) ≤
      𝔼[fun ω => L.toFun (zsharpMinibatchSequence G w0 η ρ π Qp T ω)] := by
    have h_mono := integral_mono (μ := ℙ) (integrable_const (sInf (Set.range L.toFun)))
      (integrable_smooth_comp L (h.memLp_iterate hρ T))
      (fun ω => csInf_le h_bdd (Set.mem_range_self _))
    rwa [integral_const, probReal_univ, one_smul] at h_mono
  linarith

/-- **Minibatch Non-Convex Rate**: at constant learning rate `0 < η ≤ 1/(2K)` and radius
`ρ`,
$$\frac1T\sum_{t<T} E\|\nabla L(w_t)\|^2 \le
  \frac{4(L(w_0) - \inf L)}{\eta T} + 4K\eta\sigma^2 + 6K^2\rho^2.$$ -/
theorem minibatch_nonconvex_rate {η ρ : ℝ}
    (h : MinibatchOracle L G
      (zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp) ℱ σsq)
    (hη : 0 < η) (hρ : 0 ≤ ρ) (h_tight : η * (L.smoothness : ℝ) ≤ 1 / 2)
    (h_bdd : BddBelow (Set.range L.toFun)) (T : ℕ) (hT : 0 < T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        𝔼[fun ω => ‖gradient L.toFun
          (zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp t ω)‖ ^ 2] ≤
      4 * (L.toFun w0 - sInf (Set.range L.toFun)) / (η * T) +
        4 * (L.smoothness : ℝ) * η * σsq + 6 * (L.smoothness : ℝ) ^ 2 * ρ ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h_sum := minibatch_sum_descent h (fun _ => hη.le) (fun _ => hρ) (fun _ => h_tight)
    h_bdd T
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    minibatchPenalty] at h_sum
  have h_scaled := mul_le_mul_of_nonneg_left h_sum (by positivity : 0 ≤ 4 / (η * T))
  convert h_scaled using 1
  · field_simp
  · field_simp
    ring

/-- **Minibatch $O(1/\sqrt T)$ Rate**: with $\eta = 1/(2K\sqrt T)$ the optimization and
noise terms both decay like $1/\sqrt T$. The remaining $6K^2\rho^2$ is a floor set by the
perturbation radius, so convergence to a critical point needs $\rho \to 0$. -/
theorem minibatch_nonconvex_rate_sqrt {ρ : ℝ} (T : ℕ) (hT : 0 < T)
    (hK : 0 < (L.smoothness : ℝ))
    (h : MinibatchOracle L G (zsharpMinibatchSequence G w0
      (fun _ => 1 / (2 * (L.smoothness : ℝ) * √T)) (fun _ => ρ) π Qp) ℱ σsq)
    (hρ : 0 ≤ ρ) (h_bdd : BddBelow (Set.range L.toFun)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        𝔼[fun ω => ‖gradient L.toFun (zsharpMinibatchSequence G w0
          (fun _ => 1 / (2 * (L.smoothness : ℝ) * √T)) (fun _ => ρ) π Qp t ω)‖ ^ 2] ≤
      (8 * (L.smoothness : ℝ) * (L.toFun w0 - sInf (Set.range L.toFun)) + 2 * σsq) / √T +
        6 * (L.smoothness : ℝ) ^ 2 * ρ ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h_sqrt : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have h_one : 1 ≤ √(T : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hT)
  have h_tight : 1 / (2 * (L.smoothness : ℝ) * √T) * (L.smoothness : ℝ) ≤ 1 / 2 := by
    rw [show 1 / (2 * (L.smoothness : ℝ) * √T) * (L.smoothness : ℝ) = 1 / 2 * (1 / √T) by
      field_simp]
    have h_inv : 1 / √(T : ℝ) ≤ 1 := (div_le_one h_sqrt).mpr h_one
    linarith
  refine (minibatch_nonconvex_rate h (by positivity) hρ h_tight h_bdd T hT).trans
    (le_of_eq ?_)
  have h_mul : √(T : ℝ) * √T = T := Real.mul_self_sqrt hT_pos.le
  have h_den : 1 / (2 * (L.smoothness : ℝ) * √T) * T = √T / (2 * (L.smoothness : ℝ)) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -(2 * (L.smoothness : ℝ)) * h_mul
  have h_first : 4 * (L.toFun w0 - sInf (Set.range L.toFun)) /
      (1 / (2 * (L.smoothness : ℝ) * √T) * T) =
      8 * (L.smoothness : ℝ) * (L.toFun w0 - sInf (Set.range L.toFun)) / √T := by
    rw [h_den]
    field_simp
    ring
  have h_second : 4 * (L.smoothness : ℝ) * (1 / (2 * (L.smoothness : ℝ) * √T)) * σsq =
      2 * σsq / √T := by
    field_simp
    ring
  rw [h_first, h_second, add_div]

end LeanSharp
