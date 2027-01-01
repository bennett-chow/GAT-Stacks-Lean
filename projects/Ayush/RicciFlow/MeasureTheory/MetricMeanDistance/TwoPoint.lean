/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic
import RicciFlow.MeasureTheory.MetricVariance.TwoPoint
/-! # Independent mean distance of two-point probabilities
The equal-weight probability on two points has independent mean distance half their distance,
and a point mass has independent mean distance zero.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal
namespace MeasureTheory

/-- Independent mean distance of an equal-weight pair is half the separation. -/
theorem metricMeanDistance_uniformPair {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (x y : Y) :
    metricMeanDistance (uniformPair x y : Measure Y) (uniformPair x y) = edist x y / 2 := by
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [one_div, ← mul_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [coe_uniformPair, metricMeanDistance, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, edist_self, edist_comm y x]
  calc
    _ = (1 / 2 : ℝ≥0∞) * (1 / 2 + 1 / 2) * edist x y := by ring
    _ = _ := by rw [hhalf]; simp [ENNReal.div_eq_inv_mul, mul_comm]

/-- A point mass has zero independent mean distance. -/
theorem metricMeanDistance_dirac_self {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (y : Y) :
    metricMeanDistance (Measure.dirac y) (Measure.dirac y) = 0 := by
  simp [metricMeanDistance]

end MeasureTheory
