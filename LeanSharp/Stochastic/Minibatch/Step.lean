/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Perturbation
import LeanSharp.Core.Taylor.SmoothDescent
import LeanSharp.Theory.Dynamics.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.Process.Adapted

/-!
# The Minibatch ZSharp Step

This module defines the stochastic update of arXiv:2505.02369. One minibatch supplies a
gradient field `G : W ι → W ι`; the ascent step is computed from the filtered `G w`, and
the descent uses the raw `G` at the perturbed point. Both evaluations use the same
minibatch, as in the paper.

## Main definitions

* `zsharpMinibatchStep`: one update from a minibatch gradient field.
* `zsharpMinibatchSequence`: the iterates driven by a sequence of random fields.
* `minibatchNoise`: the gradient error of a minibatch at the current iterate.
* `MinibatchOracle`: per-sample smoothness, conditional unbiasedness and bounded
  conditional variance of the raw gradient.

## Main theorems

* `zsharpMinibatchStep_gradient`: with the full gradient the step is `zsharpStep`.
* `minibatch_step_descent`: pathwise descent, linear in the noise and its square.
-/

namespace LeanSharp

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- One ZSharp update from the minibatch gradient field `G`:
$w^+ = w - \eta\, G(w + \varepsilon)$ with $\varepsilon$ the filtered ascent step at
`G w`. -/
noncomputable def zsharpMinibatchStep (G : W ι → W ι) (w : W ι) (η ρ : ℝ)
    (π : ι → Λ) (Qp : ℝ) : W ι :=
  w - η • G (w + zsharpAscent (G w) π ρ Qp)

/-- **Full-Batch Consistency**: with the true gradient as the field, the minibatch step is
the deterministic `zsharpStep`. -/
theorem zsharpMinibatchStep_gradient (L : W ι → ℝ) (w : W ι) (η : ℕ → ℝ) (t : ℕ)
    (π : ι → Λ) (ρ Qp : ℝ) :
    zsharpMinibatchStep (gradient L) w (η t) ρ π Qp = zsharpStep L w η t π ρ Qp := rfl

/-- The scalar core of the pathwise bound, with `d` the gradient norm, `x` its inner
product with the noise, `s` the squared noise norm, `ip` the inner product with the
descent direction and `h` the squared norm of that direction. -/
private lemma minibatch_scalar_bound {η K ρ d x s σ ip h : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (h_tight : η * K ≤ 1 / 2) (h_ip : d ^ 2 + x - K * ρ * d ≤ ip)
    (h_sq : h ≤ 2 * (d ^ 2 + 2 * x + s) + 2 * (K * ρ) ^ 2) :
    -(η * ip) + K / 2 * (η ^ 2 * h) ≤
      -(η / 4) * d ^ 2 + (K * η ^ 2 * σ + 3 / 2 * η * K ^ 2 * ρ ^ 2) +
        ((2 * K * η ^ 2 - η) * x + K * η ^ 2 * (s - σ)) := by
  have h_young : K * ρ * d ≤ d ^ 2 / 4 + (K * ρ) ^ 2 := by
    linarith [sq_nonneg (d / 2 - K * ρ)]
  have h_first := mul_le_mul_of_nonneg_left (h_ip.trans' (by linarith :
    d ^ 2 + x - (d ^ 2 / 4 + (K * ρ) ^ 2) ≤ _)) hη
  have h_second := mul_le_mul_of_nonneg_left h_sq (by positivity : 0 ≤ K / 2 * η ^ 2)
  have h_third := mul_le_mul_of_nonneg_left h_tight
    (by positivity : 0 ≤ η * (d ^ 2 + (K * ρ) ^ 2))
  linarith

/-- **Pathwise Minibatch Descent**: for a `K`-smooth loss, a `K`-Lipschitz minibatch field
and $\eta K \le 1/2$, one step decreases the loss by $(\eta/4)\|\nabla L(w)\|^2$ up to
an explicit constant, plus two terms in the noise `ξ = G w - ∇L(w)`: one linear in
$\langle\nabla L(w), \xi\rangle$ and one in $\|\xi\|^2 - \sigma^2$. The first averages to
zero and the second to something nonpositive. -/
theorem minibatch_step_descent (L : SmoothObjective ι) (G : W ι → W ι)
    (hG : LipschitzWith L.smoothness G) (w : W ι) (η ρ σsq : ℝ) (π : ι → Λ) (Qp : ℝ)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (h_tight : η * (L.smoothness : ℝ) ≤ 1 / 2) :
    L.toFun (zsharpMinibatchStep G w η ρ π Qp) ≤
      L.toFun w - (η / 4) * ‖gradient L.toFun w‖ ^ 2 +
        ((L.smoothness : ℝ) * η ^ 2 * σsq + 3 / 2 * η * (L.smoothness : ℝ) ^ 2 * ρ ^ 2) +
        ((2 * (L.smoothness : ℝ) * η ^ 2 - η) *
            inner ℝ (gradient L.toFun w) (G w - gradient L.toFun w) +
          (L.smoothness : ℝ) * η ^ 2 * (‖G w - gradient L.toFun w‖ ^ 2 - σsq)) := by
  set D := gradient L.toFun w
  set h := G (w + zsharpAscent (G w) π ρ Qp) with hh
  have hK : 0 ≤ (L.smoothness : ℝ) := L.smoothness.coe_nonneg
  have h_err : ‖h - G w‖ ≤ (L.smoothness : ℝ) * ρ := by
    have h_lip := hG.norm_sub_le (w + zsharpAscent (G w) π ρ Qp) w
    rw [add_sub_cancel_left] at h_lip
    exact h_lip.trans (mul_le_mul_of_nonneg_left (norm_zsharpAscent_le _ π ρ Qp hρ) hK)
  have h_ip : ‖D‖ ^ 2 + inner ℝ D (G w - D) - (L.smoothness : ℝ) * ρ * ‖D‖ ≤
      inner ℝ D h := by
    have h_cs := neg_le_of_abs_le (abs_real_inner_le_norm D (h - G w))
    have h_mul := mul_le_mul_of_nonneg_left h_err (norm_nonneg D)
    rw [inner_sub_right] at h_cs ⊢
    rw [real_inner_self_eq_norm_sq]
    linarith
  have h_sq : ‖h‖ ^ 2 ≤ 2 * (‖D‖ ^ 2 + 2 * inner ℝ D (G w - D) + ‖G w - D‖ ^ 2) +
      2 * ((L.smoothness : ℝ) * ρ) ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
    have h_tri := norm_add_le (G w) (h - G w)
    rw [add_sub_cancel] at h_tri
    have h_pow := pow_le_pow_left₀ (norm_nonneg h) (h_tri.trans (add_le_add_right h_err _)) 2
    linarith [sq_nonneg (‖G w‖ - (L.smoothness : ℝ) * ρ)]
  have h_smooth := smooth_descent L w (-(η • h))
  rw [inner_neg_right, inner_smul_right, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, ← sub_eq_add_neg] at h_smooth
  have h_scalar := minibatch_scalar_bound (σ := σsq) hη hK h_tight h_ip h_sq
  rw [zsharpMinibatchStep, ← hh]
  linarith

variable {Ω : Type*} [MeasureSpace Ω]

/-- The ZSharp iterates driven by the random gradient fields `G t ω`, with learning rate
`η t` and radius `ρ t`. -/
noncomputable def zsharpMinibatchSequence (G : ℕ → Ω → W ι → W ι) (w0 : W ι)
    (η ρ : ℕ → ℝ) (π : ι → Λ) (Qp : ℝ) : ℕ → Ω → W ι
  | 0, _ => w0
  | t + 1, ω => zsharpMinibatchStep (G t ω)
      (zsharpMinibatchSequence G w0 η ρ π Qp t ω) (η t) (ρ t) π Qp

/-- The gradient error of minibatch `t` at the current iterate. -/
noncomputable def minibatchNoise (L : W ι → ℝ) (G : ℕ → Ω → W ι → W ι)
    (w : ℕ → Ω → W ι) (t : ℕ) (ω : Ω) : W ι :=
  G t ω (w t ω) - gradient L (w t ω)

/-- **Minibatch Oracle**: the assumptions on the random gradient fields along a process
`w`. Every condition concerns the raw gradient. Unbiasedness and the variance bound are
only required at the current iterate, not at the perturbed point, where the ascent step
and the minibatch are correlated. -/
structure MinibatchOracle (L : SmoothObjective ι) (G : ℕ → Ω → W ι → W ι)
    (w : ℕ → Ω → W ι) (ℱ : Filtration ℕ ‹MeasureSpace Ω›.toMeasurableSpace)
    (σsq : ℝ) : Prop where
  /-- Each minibatch loss is as smooth as the full loss. -/
  sample_lipschitz : ∀ t ω, LipschitzWith L.smoothness (G t ω)
  /-- The iterate is determined by the past. -/
  adapted : ∀ t, StronglyMeasurable[ℱ t] (w t)
  /-- The noise is square integrable. -/
  noise_memLp : ∀ t, MemLp (minibatchNoise L.toFun G w t) 2 ℙ
  /-- The minibatch gradient is conditionally unbiased. -/
  noise_mean : ∀ t, ℙ[minibatchNoise L.toFun G w t | ℱ t] =ᵐ[ℙ] 0
  /-- The conditional variance is at most `σsq`. -/
  noise_variance : ∀ t,
    ℙ[fun ω => ‖minibatchNoise L.toFun G w t ω‖ ^ 2 | ℱ t] ≤ᵐ[ℙ] fun _ => σsq

end LeanSharp
