/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanSharp.Core.Perturbation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability of the Ascent Step

The percentile filter is discontinuous, so the measurability of the ZSharp ascent step does
not follow from continuity. This module proves it from the rank-counting form of the mask.

## Main theorems

* `measurable_absDev`: the absolute deviation of a coordinate is measurable.
* `measurable_percentileFilteredGradient`: the percentile filter is measurable.
* `measurable_zsharpAscent`: so is the ascent step.
-/

namespace LeanSharp

open MeasureTheory

variable {ι : Type*} [Fintype ι] {Λ : Type*} [DecidableEq Λ]

omit [Fintype ι] in
/-- Coordinates are measurable. -/
private lemma measurable_coord [Finite ι] (i : ι) : Measurable fun g : W ι => g i := by
  haveI := Fintype.ofFinite ι
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- The absolute deviation of a coordinate is measurable in the gradient. -/
lemma measurable_absDev (π : ι → Λ) (i : ι) : Measurable fun g : W ι => absDev g π i := by
  have h_mean : Measurable fun g : W ι => blockMean g π (π i) :=
    (Finset.measurable_sum _ fun k _ => measurable_coord k).div_const _
  exact continuous_abs.measurable.comp ((measurable_coord i).sub h_mean)

/-- The percentile filter is measurable. -/
theorem measurable_percentileFilteredGradient (π : ι → Λ) (Qp : ℝ) :
    Measurable fun g : W ι => percentileFilteredGradient g π Qp := by
  have h_card (i : ι) : Measurable fun g : W ι => (strictlyBelow g π i).card := by
    simp only [strictlyBelow, Finset.card_filter]
    exact Finset.measurable_sum _ fun k _ => Measurable.ite
      (measurableSet_lt (measurable_absDev π k) (measurable_absDev π i))
      measurable_const measurable_const
  have h_coord (i : ι) : Measurable fun g : W ι => percentileFilteredGradient g π Qp i :=
    (measurable_coord i).mul (Measurable.ite (measurableSet_le measurable_const (h_card i))
      measurable_const measurable_const)
  exact (PiLp.continuous_toLp 2 fun _ : ι => ℝ).measurable.comp (measurable_pi_lambda _ h_coord)

/-- The ZSharp ascent step is measurable in the gradient. -/
theorem measurable_zsharpAscent (π : ι → Λ) (ρ Qp : ℝ) :
    Measurable fun g : W ι => zsharpAscent g π ρ Qp := by
  have h_filter := measurable_percentileFilteredGradient π Qp
  have h_unit {f : W ι → W ι} (hf : Measurable f) : Measurable fun g => (ρ / ‖f g‖) • f g :=
    (measurable_const.div hf.norm).smul hf
  exact Measurable.ite (measurableSet_eq_fun h_filter.norm measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      measurable_const (h_unit measurable_id)) (h_unit h_filter)

end LeanSharp
