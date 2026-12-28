/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Perturbation

/-!
# Percentile Filtering With a Pooled Cutoff

The paper can be read in two ways. Its official code computes the percentile of the
absolute Z-scores inside each layer, which is what `percentileTailMask` does. Its
equation (3) takes the percentile of the whole vector $|\Omega(\nabla L(w))|$, so that
layers compete for the kept coordinates. This module defines the second reading and shows
that the two agree for a single layer. Results stated for one layer therefore hold for both.

## Main definitions

* `pooledTailMask`: keeps the largest absolute Z-scores over all layers together.
* `pooledFilteredGradient`: the gradient filtered by that mask.
* `pooledAscent`: the ZSharp ascent step with the pooled filter.

## Main theorems

* `pooledTailMask_isZeroOne`: the mask is `0`/`1`-valued.
* `norm_pooled_filtered_gradient_le`: the filter does not increase the norm.
* `norm_pooledAscent_le`: the ascent step stays inside the ball of radius `ρ`.
* `pooledTailMask_const`: for a single layer the pooled mask is `percentileTailMask`.
* `pooledAscent_const`: for a single layer the ascent step is `zsharpAscent`.
-/

namespace LeanSharp

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

/-- The mask of the paper's equation (3): keep `i` when at least `⌈Q_p * n⌉` of all `n`
coordinates have a strictly smaller absolute Z-score. Z-scores use the statistics of each
coordinate's own layer. -/
noncomputable def pooledTailMask (g : W ι) (π : ι → Λ) (Qp : ℝ) : W ι :=
  WithLp.toLp 2 fun i =>
    if ⌈Qp * (Fintype.card ι : ℝ)⌉₊ ≤
      (Finset.univ.filter fun k => absZScore g π k < absZScore g π i).card then 1 else 0

/-- The gradient filtered with the pooled cutoff. -/
noncomputable def pooledFilteredGradient (g : W ι) (π : ι → Λ) (Qp : ℝ) : W ι :=
  hadamard g (pooledTailMask g π Qp)

/-- The ZSharp ascent step with the pooled cutoff, including the fallback to SAM. -/
noncomputable def pooledAscent (g : W ι) (π : ι → Λ) (ρ Qp : ℝ) : W ι :=
  let g_f := pooledFilteredGradient g π Qp
  if ‖g_f‖ = 0 then (if ‖g‖ = 0 then 0 else (ρ / ‖g‖) • g) else (ρ / ‖g_f‖) • g_f

/-- The pooled mask is `0`/`1`-valued. -/
theorem pooledTailMask_isZeroOne (g : W ι) (π : ι → Λ) (Qp : ℝ) :
    IsZeroOneMask (pooledTailMask g π Qp) := by
  intro i
  change (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Contraction**: the pooled filter does not increase the norm. -/
theorem norm_pooled_filtered_gradient_le (g : W ι) (π : ι → Λ) (Qp : ℝ) :
    ‖pooledFilteredGradient g π Qp‖ ≤ ‖g‖ :=
  norm_hadamard_le_of_zeroOne g _ (pooledTailMask_isZeroOne g π Qp)

/-- **Ascent Radius**: the pooled ascent step stays inside the ball of radius `ρ`. -/
theorem norm_pooledAscent_le (g : W ι) (π : ι → Λ) (ρ Qp : ℝ) (hρ : 0 ≤ ρ) :
    ‖pooledAscent g π ρ Qp‖ ≤ ρ := by
  have h_scaled (v : W ι) (hv : ‖v‖ ≠ 0) : ‖(ρ / ‖v‖) • v‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hv]
  simp only [pooledAscent]
  split_ifs with h_filtered h_grad
  · rwa [norm_zero]
  · exact h_scaled g h_grad
  · exact h_scaled _ h_filtered

/-- **One Layer, One Filter**: for a single layer the pooled cutoff and the per-layer
cutoff give the same mask, also when the layer is constant. -/
theorem pooledTailMask_const (g : W ι) (Qp : ℝ) (l₀ : Λ) :
    pooledTailMask g (fun _ : ι => l₀) Qp = percentileTailMask g (fun _ : ι => l₀) Qp := by
  have h_rank (i k : ι) : absZScore g (fun _ : ι => l₀) k < absZScore g (fun _ => l₀) i ↔
      absDev g (fun _ : ι => l₀) k < absDev g (fun _ => l₀) i := by
    rcases (Real.sqrt_nonneg (blockVariance g (fun _ : ι => l₀) l₀)).eq_or_lt with h | h
    · haveI : Nonempty ι := ⟨i⟩
      have h_var : vectorVariance g = 0 := by
        rw [← blockVariance_const g l₀]
        refine (Real.sqrt_eq_zero ?_).mp h.symm
        rw [blockVariance_const]
        exact vectorVariance_nonneg g
      have h_dev (j : ι) : absDev g (fun _ : ι => l₀) j = 0 := by
        unfold absDev
        rw [blockMean_const, eq_mean_of_vectorVariance_eq_zero g h_var j, sub_self, abs_zero]
      simp only [absZScore, h_dev, zero_div]
    · exact absZScore_lt_iff_absDev_lt g _ i k rfl h
  ext i
  change (if _ then (1 : ℝ) else 0) = if _ then (1 : ℝ) else 0
  simp only [h_rank, strictlyBelow, fiber_const, Finset.card_univ]

/-- For a single layer the pooled ascent step is `zsharpAscent`. -/
theorem pooledAscent_const (g : W ι) (ρ Qp : ℝ) (l₀ : Λ) :
    pooledAscent g (fun _ : ι => l₀) ρ Qp = zsharpAscent g (fun _ : ι => l₀) ρ Qp := by
  simp only [pooledAscent, zsharpAscent, pooledFilteredGradient, percentileFilteredGradient,
    pooledTailMask_const]

end LeanSharp
