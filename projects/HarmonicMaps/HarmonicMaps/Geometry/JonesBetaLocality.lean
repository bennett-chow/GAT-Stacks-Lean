/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBeta

/-!
# Locality of the actual Jones number

Restricting the measure outside its query ball preserves the true affine-
plane infimum, including all real radii and arbitrary restriction sets.
-/

open Set Metric MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Restriction to any set containing the complete query ball preserves the
actual Jones number. No measurable-set, finite-mass, or positive-radius
assumption is needed. -/
theorem Measure.jonesBetaSq_restrict_of_ball_subset (μ : Measure E)
    (k : ℕ) (x : E) (r : ℝ) {S : Set E} (hS : ball x r ⊆ S) :
    (μ.restrict S).jonesBetaSq k x r = μ.jonesBetaSq k x r := by
  simp only [Measure.jonesBetaSq, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr hS]

end MeasureTheory
