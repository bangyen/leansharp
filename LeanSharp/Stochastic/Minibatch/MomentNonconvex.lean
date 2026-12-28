/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Stochastic.Minibatch.MomentMartingale
import LeanSharp.Stochastic.Minibatch.MomentRun

/-!
# Nonconvex Rates Under Infinite Variance

With infinite noise variance the expected loss can be infinite after one step, so the
descent bound cannot be averaged step by step. This module takes the expectation of
`averageSqGradient_rpow_le`, where the bound is first summed along a run and raised to the
power $p/2$. The algorithm is unmodified ZSharp. For plain SGD such a bound is known
(arXiv:2606.00520, Theorem 4.1).

## Main theorems

* `moment_nonconvex_average`: a bound on $E[(\text{average of } \|\nabla L(w_t)\|^2)^{p/2}]$.
* `moment_nonconvex_rate`: with $\eta = \eta_0 T^{-1/p}$ it is $O(T^{-(p-1)/2})$ up to a floor
  of $12(K\rho)^p$.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
variable {L : SmoothObjective ι} {G : ℕ → Ω → W ι → W ι} {w0 : W ι}
variable {π : ι → Λ} {Qp p M : ℝ}
variable {ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace}

/-- **Average Gradient Under Infinite Variance**: for a `K`-smooth loss bounded below by `m`
and $\eta K \le 1/2$, the $p/2$-th moment of the average squared gradient norm is at most
$2(4(L(w_0) - m)/(\eta T))^{p/2} + 12(K\rho)^p + 2(4K\eta)^{p/2} M T^{1-p/2} + 96 M T^{1-p}$. -/
theorem moment_nonconvex_average {η ρ m : ℝ}
    (h : ConditionalMomentOracle L G
      (zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp) ℱ p M)
    (h_low : ∀ v, m ≤ L.toFun v) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hM : 0 < M) (h_tight : η * (L.smoothness : ℝ) ≤ 1 / 2) {T : ℕ} (hT : 0 < T) :
    𝔼[fun ω => averageSqGradient L.toFun
        (zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp) T ω ^ (p / 2)] ≤
      2 * (4 * (L.toFun w0 - m) / (η * T)) ^ (p / 2) + 12 * ((L.smoothness : ℝ) * ρ) ^ p +
        2 * (4 * (L.smoothness : ℝ) * η) ^ (p / 2) * M * T ^ (1 - p / 2) +
        96 * M * T ^ (1 - p) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 ≤ p / 2 := by linarith
  have hr1 : p / 2 ≤ 1 := by linarith
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw := h.toMomentOracle.memLp_iterate fun _ => hρ
  have h_run := averageSqGradient_rpow_le (w0 := w0) (π := π) (Qp := Qp) h.sample_lipschitz
    h_low hp1 hp2 hη hρ h_tight hT
  set w := zsharpMinibatchSequence G w0 (fun _ => η) (fun _ => ρ) π Qp
  set K : ℝ := (L.smoothness : ℝ)
  have hK : 0 ≤ K := L.smoothness.coe_nonneg
  set X := fun ω => ∑ t ∈ Finset.range T, (inner ℝ (gradient L.toFun (w t ω))
    (minibatchNoise L.toFun G w t ω) : ℝ)
  set V := averageSqGradient L.toFun w T
  set S := ∫ ω, V ω ^ (p / 2) ∂ℙ
  have hV0 (ω : Ω) : 0 ≤ V ω := averageSqGradient_nonneg _ _ _ _
  have h_grad (t : ℕ) := integrable_rpow_of_memLp hp0.le (memLp_gradient_comp L (hw t))
  have h_noise (t : ℕ) := integrable_rpow_of_memLp hp0.le (h.noise_memLp t)
  have hX_mem : MemLp X (ENNReal.ofReal p) ℙ :=
    memLp_finset_sum _ fun t _ => (h.memLp_gradient_noise hp1 hM.le (hw t)).1
  have hX_int := integrable_rpow_of_memLp hp0.le hX_mem
  -- The quantity to bound is integrable.
  have hV_int : Integrable (fun ω => V ω ^ (p / 2)) ℙ := by
    have h_sum : Integrable (fun ω => (1 / (T : ℝ)) ^ (p / 2) *
        ∑ t ∈ Finset.range T, ‖gradient L.toFun (w t ω)‖ ^ p) ℙ :=
      (integrable_finset_sum _ fun t _ => h_grad t).const_mul _
    have hV_meas : AEMeasurable V ℙ :=
      (Finset.aemeasurable_fun_sum _ fun t _ =>
        (memLp_gradient_comp L (hw t)).aestronglyMeasurable.norm.aemeasurable.pow_const
          2).div_const _
    refine h_sum.mono' (hV_meas.pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hV0 ω) _)]
    have h_eq : V ω = 1 / T * ∑ t ∈ Finset.range T, ‖gradient L.toFun (w t ω)‖ ^ 2 :=
      (one_div_mul_eq_div _ _).symm
    rw [h_eq, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun t _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (sum_sq_rpow_le hp0 hp2 _ (fun _ => norm_nonneg _) T)
      (by positivity)
  -- The linear term is absorbed into the left side with weight `a`.
  set τ := (T : ℝ) ^ (p / 2)
  set τ' := (T : ℝ) ^ (1 - p / 2)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hT0 _
  have hτ' : 0 < τ' := Real.rpow_pos_of_pos hT0 _
  have h_split : τ * τ' = T := by
    rw [← Real.rpow_add hT0, add_sub_cancel, Real.rpow_one]
  have h_ratio : τ' / τ = (T : ℝ) ^ (1 - p) := by
    rw [← Real.rpow_sub hT0]
    congr 1
    ring
  have ha : 0 < 24 * M * τ' := by positivity
  have h_young (ω : Ω) :
      ‖X ω‖ ^ (p / 2) ≤ 24 * M * τ' / 2 + ‖X ω‖ ^ p / (2 * (24 * M * τ')) := by
    have h_sq : ‖X ω‖ ^ p = (‖X ω‖ ^ (p / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    rw [h_sq, div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (‖X ω‖ ^ (p / 2) - 24 * M * τ')]
  set A := (4 * (L.toFun w0 - m) / (η * T)) ^ (p / 2)
  set c := (4 * K * η / T) ^ (p / 2)
  have hc0 : 0 ≤ c := by positivity
  have h_left : Integrable (fun ω => (A + 6 * (K * ρ) ^ p + 48 * M * (τ' / τ)) +
      1 / (12 * M * T) * ‖X ω‖ ^ p) ℙ := (integrable_const _).add (hX_int.const_mul _)
  have h_right : Integrable (fun ω => c * ∑ t ∈ Finset.range T,
      ‖minibatchNoise L.toFun G w t ω‖ ^ p) ℙ :=
    (integrable_finset_sum _ fun t _ => h_noise t).const_mul _
  have h_int : S ≤ _ := integral_mono hV_int (h_left.add h_right) fun ω => by
    refine (h_run ω).trans (add_le_add_left ?_ _)
    have h_mul := mul_le_mul_of_nonneg_left (h_young ω) (by positivity : 0 ≤ 4 / τ)
    have h_eq : 4 / τ * (24 * M * τ' / 2 + ‖X ω‖ ^ p / (2 * (24 * M * τ'))) =
        48 * M * (τ' / τ) + 1 / (12 * M * T) * ‖X ω‖ ^ p := by
      rw [← h_split]
      field_simp
      ring
    rw [h_eq] at h_mul
    linarith
  have h_total := integral_add h_left h_right
  have h_main := integral_add (integrable_const (μ := (ℙ : Measure Ω))
    (A + 6 * (K * ρ) ^ p + 48 * M * (τ' / τ))) (hX_int.const_mul (1 / (12 * M * T)))
  rw [integral_const, probReal_univ, one_smul, integral_const_mul] at h_main
  rw [integral_const_mul, integral_finset_sum _ fun t _ => h_noise t] at h_total
  have h_noise_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖minibatchNoise L.toFun G w t ω‖ ^ p ∂ℙ ≤
      T * M := by
    refine (Finset.sum_le_sum fun t _ => h.noise_moment t).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_grad_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖gradient L.toFun (w t ω)‖ ^ p ∂ℙ ≤ T * S := by
    rw [← integral_finset_sum _ fun t _ => h_grad t, ← integral_const_mul]
    exact integral_mono (integrable_finset_sum _ fun t _ => h_grad t) (hV_int.const_mul _)
      fun ω => sum_rpow_le_average L.toFun w hp0 hp2 hT ω
  have hX_bound : 1 / (12 * M * T) * ∫ ω, ‖X ω‖ ^ p ∂ℙ ≤ S / 2 := by
    have h_mul := mul_le_mul_of_nonneg_left
      ((h.integral_sum_gradient_noise_le hp1 hp2 hM.le hw T).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h_grad_sum hM.le) (by norm_num : (0 : ℝ) ≤ 6)))
      (by positivity : 0 ≤ 1 / (12 * M * T))
    refine h_mul.trans (le_of_eq ?_)
    field_simp
    ring
  have h_noise_term : c * (T * M) = (4 * K * η) ^ (p / 2) * M * τ' := by
    have h_div : c = (4 * K * η) ^ (p / 2) / τ := Real.div_rpow (by positivity) hT0.le _
    rw [h_div, ← h_split]
    field_simp
  have h_noise_le := mul_le_mul_of_nonneg_left h_noise_sum hc0
  rw [h_noise_term] at h_noise_le
  rw [← h_ratio]
  have h_final := h_int.trans (h_total.trans (congrArg (· + _) h_main)).le
  linarith

/-- **Rate Under Infinite Variance**: with $\eta = \eta_0 T^{-1/p}$ and $\eta_0 K \le 1/2$, the
$p/2$-th moment of the average squared gradient norm is $O(T^{-(p-1)/2})$ up to the floor
$12(K\rho)^p$ set by the radius. At $p = 2$ the rate is $T^{-1/2}$. -/
theorem moment_nonconvex_rate {η₀ ρ m : ℝ} {T : ℕ}
    (h : ConditionalMomentOracle L G (zsharpMinibatchSequence G w0
      (fun _ => η₀ / (T : ℝ) ^ (1 / p)) (fun _ => ρ) π Qp) ℱ p M)
    (h_low : ∀ v, m ≤ L.toFun v) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hη : 0 < η₀) (hρ : 0 ≤ ρ)
    (hM : 0 < M) (h_tight : η₀ * (L.smoothness : ℝ) ≤ 1 / 2) (hT : 0 < T) :
    𝔼[fun ω => averageSqGradient L.toFun (zsharpMinibatchSequence G w0
        (fun _ => η₀ / (T : ℝ) ^ (1 / p)) (fun _ => ρ) π Qp) T ω ^ (p / 2)] ≤
      (2 * (4 * (L.toFun w0 - m) / η₀) ^ (p / 2) +
        2 * (4 * (L.smoothness : ℝ) * η₀) ^ (p / 2) * M + 96 * M) / T ^ ((p - 1) / 2) +
        12 * ((L.smoothness : ℝ) * ρ) ^ p := by
  have hp0 : 0 < p := by linarith
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hK : 0 ≤ (L.smoothness : ℝ) := L.smoothness.coe_nonneg
  have h_gap : 0 ≤ L.toFun w0 - m := sub_nonneg.mpr (h_low w0)
  have h_root : 1 ≤ (T : ℝ) ^ (1 / p) := Real.one_le_rpow hT1 (by positivity)
  have h_small : η₀ / (T : ℝ) ^ (1 / p) * (L.smoothness : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (div_le_self hη.le h_root) hK).trans h_tight
  have h_avg := moment_nonconvex_average h h_low hp1 hp2 (by positivity) hρ hM h_small hT
  have h_half : ((T : ℝ) ^ (1 / p)) ^ (p / 2) = (T : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hT0.le]
    congr 1
    field_simp
  have h_exp : (T : ℝ) ^ (1 / 2 - p / 2 : ℝ) = 1 / T ^ ((p - 1) / 2) := by
    rw [one_div ((T : ℝ) ^ ((p - 1) / 2)), ← Real.rpow_neg hT0.le]
    congr 1
    ring
  have h_gap_term : (4 * (L.toFun w0 - m) / (η₀ / (T : ℝ) ^ (1 / p) * T)) ^ (p / 2) =
      (4 * (L.toFun w0 - m) / η₀) ^ (p / 2) / T ^ ((p - 1) / 2) := by
    rw [show 4 * (L.toFun w0 - m) / (η₀ / (T : ℝ) ^ (1 / p) * T) =
      4 * (L.toFun w0 - m) / η₀ * ((T : ℝ) ^ (1 / p) / T) by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) hT0.le,
      h_half, ← Real.rpow_sub hT0, h_exp, mul_one_div]
  have h_noise_term : (4 * (L.smoothness : ℝ) * (η₀ / (T : ℝ) ^ (1 / p))) ^ (p / 2) * M *
      T ^ (1 - p / 2) =
      (4 * (L.smoothness : ℝ) * η₀) ^ (p / 2) * M / T ^ ((p - 1) / 2) := by
    have h_exp : (T : ℝ) ^ (1 - p / 2) = T ^ (1 / 2 : ℝ) / T ^ ((p - 1) / 2) := by
      rw [← Real.rpow_sub hT0]
      congr 1
      ring
    rw [← mul_div_assoc, Real.div_rpow (by positivity) (by positivity), h_half, h_exp]
    field_simp
  have h_last : (T : ℝ) ^ (1 - p) ≤ 1 / T ^ ((p - 1) / 2) := by
    rw [one_div, ← Real.rpow_neg hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  rw [h_gap_term, mul_assoc 2, mul_assoc 2, h_noise_term] at h_avg
  have h_tail := mul_le_mul_of_nonneg_left h_last (by positivity : 0 ≤ 96 * M)
  refine h_avg.trans ?_
  rw [add_div, add_div, mul_assoc 2 _ M, mul_div_assoc 2, mul_div_assoc 2]
  rw [mul_one_div] at h_tail
  linarith

end LeanSharp
