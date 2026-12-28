/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.Step
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The Descent Bound Along a Single Run

This module sums the pathwise descent bound of `minibatch_step_descent` over a run and
raises it to the power $p/2 \le 1$. No expectation is taken, so nothing has to be integrable.

## Main definitions

* `averageSqGradient`: the average of $\|\nabla L(w_t)\|^2$ over the first `T` steps.

## Main theorems

* `averageSqGradient_nonneg`: the average is nonnegative.
* `averageSqGradient_le`: the bound along a single run.
* `sum_sq_rpow_le`: $(\sum_t a_t^2)^{p/2} \le \sum_t a_t^p$ for nonnegative terms.
* `sum_rpow_le_average`: the average of $\|\nabla L(w_t)\|^p$ is at most the average square
  to the power $p/2$.
* `averageSqGradient_rpow_le`: the bound along a run to the power $p/2$.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*}
variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 : W ι}
variable {π : ι → Λ} {Qp p : ℝ}

/-- The average of $\|\nabla L(w_t)\|^2$ over the first `T` steps of a run. -/
noncomputable def averageSqGradient (L : W ι → ℝ) (w : ℕ → Ω → W ι) (T : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range T, ‖gradient L (w t ω)‖ ^ 2) / T

/-- The average squared gradient norm is nonnegative. -/
lemma averageSqGradient_nonneg (L : W ι → ℝ) (w : ℕ → Ω → W ι) (T : ℕ) (ω : Ω) :
    0 ≤ averageSqGradient L w T ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) T.cast_nonneg

/-- **Bound Along a Run**: the descent bound summed over `T` steps, before any expectation. -/
theorem averageSqGradient_le {η ρ m : ℝ} (hG : ∀ t ω, LipschitzWith L.smoothness (G t ω))
    (h_low : ∀ v, m ≤ L.toFun v) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (h_tight : η * (L.smoothness : ℝ) ≤ 1 / 2) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    let w := zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp
    averageSqGradient L.toFun w T ω ≤ 4 * (L.toFun w0 - m) / (η * T) +
      6 * ((L.smoothness : ℝ) * ρ) ^ 2 +
      4 / T * ‖∑ t ∈ Finset.range T, (inner ℝ (gradient L.toFun (w t ω))
        (minibatchNoise L.toFun G w t ω) : ℝ)‖ +
      4 * (L.smoothness : ℝ) * η / T *
        ∑ t ∈ Finset.range T, ‖minibatchNoise L.toFun G w t ω‖ ^ 2 := by
  intro w
  set K : ℝ := (L.smoothness : ℝ)
  have hK : 0 ≤ K := L.smoothness.coe_nonneg
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set X := ∑ t ∈ Finset.range T, (inner ℝ (gradient L.toFun (w t ω))
    (minibatchNoise L.toFun G w t ω) : ℝ)
  set N := ∑ t ∈ Finset.range T, ‖minibatchNoise L.toFun G w t ω‖ ^ 2
  have h_sum : η / 4 * ∑ t ∈ Finset.range T, ‖gradient L.toFun (w t ω)‖ ^ 2 ≤
      L.toFun w0 - L.toFun (w T ω) + T * (3 / 2 * η * K ^ 2 * ρ ^ 2) +
        (2 * K * η ^ 2 - η) * X + K * η ^ 2 * N := by
    have h_steps := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) =>
      minibatch_step_descent L (G t ω) (hG t ω) (w t ω) η ρ 0 π Qp hη.le hρ h_tight
    have h_tele := Finset.sum_range_sub (fun t => L.toFun (w t ω)) T
    have h_next (t : ℕ) : zsharpMinibatchStep (G t ω) (w t ω) η ρ π Qp = w (t + 1) ω := rfl
    have h_noise (t : ℕ) : G t ω (w t ω) - gradient L.toFun (w t ω) =
      minibatchNoise L.toFun G w t ω := rfl
    simp only [h_next, h_noise, mul_zero, zero_add, sub_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h_steps h_tele
    have h_start : w 0 ω = w0 := rfl
    rw [h_start] at h_tele
    linarith
  have h_linear : (2 * K * η ^ 2 - η) * X ≤ η * ‖X‖ := by
    have h_abs : |2 * K * η ^ 2 - η| ≤ η := by
      have h_sq := mul_le_mul_of_nonneg_left h_tight hη.le
      rw [abs_le]
      constructor <;> linarith [mul_nonneg hK (sq_nonneg η)]
    rw [Real.norm_eq_abs]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h_abs (abs_nonneg X)
  have h_end := h_low (w T ω)
  rw [averageSqGradient, div_le_iff₀ hT0]
  have h_eq : (4 * (L.toFun w0 - m) / (η * T) + 6 * (K * ρ) ^ 2 + 4 / T * ‖X‖ +
      4 * K * η / T * N) * T = 4 / η * (L.toFun w0 - m +
        T * (3 / 2 * η * K ^ 2 * ρ ^ 2) + η * ‖X‖ + K * η ^ 2 * N) := by
    field_simp
    ring
  rw [h_eq]
  have h_scale := mul_le_mul_of_nonneg_left (h_sum.trans (by linarith :
    _ ≤ L.toFun w0 - m + T * (3 / 2 * η * K ^ 2 * ρ ^ 2) + η * ‖X‖ + K * η ^ 2 * N))
    (by positivity : 0 ≤ 4 / η)
  refine le_trans (le_of_eq ?_) h_scale
  field_simp

/-- A power of at most one splits over a finite sum of squares. -/
lemma sum_sq_rpow_le (hp0 : 0 < p) (hp2 : p ≤ 2) (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t)
    (T : ℕ) : (∑ t ∈ Finset.range T, a t ^ 2) ^ (p / 2) ≤ ∑ t ∈ Finset.range T, a t ^ p := by
  induction T with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, Real.zero_rpow (by linarith)]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine (Real.rpow_add_le_add_rpow (Finset.sum_nonneg fun t _ => sq_nonneg (a t))
      (sq_nonneg _) (by linarith) (by linarith)).trans (add_le_add ih (le_of_eq ?_))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha T)]
    congr 1
    push_cast
    ring

/-- The average of $\|\nabla L(w_t)\|^p$ is at most the $p/2$-th power of the average square. -/
lemma sum_rpow_le_average (L : W ι → ℝ) (w : ℕ → Ω → W ι) (hp0 : 0 < p)
    (hp2 : p ≤ 2) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    ∑ t ∈ Finset.range T, ‖gradient L (w t ω)‖ ^ p ≤
      T * averageSqGradient L w T ω ^ (p / 2) := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h := (Real.concaveOn_rpow (by linarith : 0 ≤ p / 2) (by linarith)).le_map_sum
    (t := Finset.range T) (w := fun _ => 1 / (T : ℝ))
    (p := fun t => ‖gradient L (w t ω)‖ ^ 2) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hT0.ne'])
    (fun _ _ => Set.mem_Ici.mpr (sq_nonneg _))
  have h_pow (t : ℕ) : (‖gradient L (w t ω)‖ ^ 2) ^ (p / 2) = ‖gradient L (w t ω)‖ ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp only [smul_eq_mul, h_pow, ← Finset.mul_sum] at h
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_iff₀ hT0, mul_comm] at h
  exact h

/-- **Bound Along a Run to the Power $p/2$**. -/
theorem averageSqGradient_rpow_le {η ρ m : ℝ}
    (hG : ∀ t ω, LipschitzWith L.smoothness (G t ω)) (h_low : ∀ v, m ≤ L.toFun v)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (h_tight : η * (L.smoothness : ℝ) ≤ 1 / 2) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    let w := zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp
    averageSqGradient L.toFun w T ω ^ (p / 2) ≤
      (4 * (L.toFun w0 - m) / (η * T)) ^ (p / 2) + 6 * ((L.smoothness : ℝ) * ρ) ^ p +
      4 / T ^ (p / 2) * ‖∑ t ∈ Finset.range T, (inner ℝ (gradient L.toFun (w t ω))
        (minibatchNoise L.toFun G w t ω) : ℝ)‖ ^ (p / 2) +
      (4 * (L.smoothness : ℝ) * η / T) ^ (p / 2) *
        ∑ t ∈ Finset.range T, ‖minibatchNoise L.toFun G w t ω‖ ^ p := by
  intro w
  have hr0 : 0 ≤ p / 2 := by linarith
  have hr1 : p / 2 ≤ 1 := by linarith
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h_run := averageSqGradient_le (w0 := w0) (π := π) (Qp := Qp) hG h_low hη hρ h_tight
    hT ω
  have h_gap : 0 ≤ L.toFun w0 - m := sub_nonneg.mpr (h_low w0)
  have hK : 0 ≤ (L.smoothness : ℝ) := L.smoothness.coe_nonneg
  have hKρ : 0 ≤ (L.smoothness : ℝ) * ρ := mul_nonneg hK hρ
  have h_const {c : ℝ} (hc : 1 ≤ c) : c ^ (p / 2) ≤ c := by
    have h := Real.rpow_le_rpow_of_exponent_le hc hr1
    rwa [Real.rpow_one] at h
  set X := ‖∑ t ∈ Finset.range T, (inner ℝ (gradient L.toFun (w t ω))
    (minibatchNoise L.toFun G w t ω) : ℝ)‖
  set N := ∑ t ∈ Finset.range T, ‖minibatchNoise L.toFun G w t ω‖ ^ 2
  have hX : 0 ≤ X := norm_nonneg _
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_radius : (6 * ((L.smoothness : ℝ) * ρ) ^ 2) ^ (p / 2) ≤
      6 * ((L.smoothness : ℝ) * ρ) ^ p := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hKρ,
      show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (h_const (by norm_num)) (Real.rpow_nonneg hKρ p)
  have h_linear : (4 / T * X) ^ (p / 2) ≤ 4 / T ^ (p / 2) * X ^ (p / 2) := by
    rw [Real.mul_rpow (by positivity) hX, Real.div_rpow (by norm_num) hT0.le]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h_const (by norm_num))
      (by positivity)) (Real.rpow_nonneg hX _)
  have h_noise : (4 * (L.smoothness : ℝ) * η / T * N) ^ (p / 2) ≤
      (4 * (L.smoothness : ℝ) * η / T) ^ (p / 2) *
        ∑ t ∈ Finset.range T, ‖minibatchNoise L.toFun G w t ω‖ ^ p := by
    rw [Real.mul_rpow (by positivity) hN]
    exact mul_le_mul_of_nonneg_left
      (sum_sq_rpow_le (by linarith) hp2 _ (fun _ => norm_nonneg _) T) (by positivity)
  refine (Real.rpow_le_rpow (averageSqGradient_nonneg _ _ _ _) h_run hr0).trans ?_
  refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr0 hr1).trans
    (add_le_add ?_ h_noise)
  refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr0 hr1).trans
    (add_le_add ?_ h_linear)
  exact (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr0 hr1).trans
    (add_le_add le_rfl h_radius)

end LeanSharp
