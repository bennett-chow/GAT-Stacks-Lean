/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeanDistanceContinuity
import RicciFlow.Bamler.MetricFlow.ConjugateVarianceBoundary
/-! # Independent mean distance and its actual iterated integral -/
universe u
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}
/-- The independent mean distance of the actual distinguished probability. -/
noncomputable def ConjugateHeatFlow.meanDistance (μ : F.ConjugateHeatFlow) (t : I) : ℝ :=
  (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal

/-- With finite self-variance, the real mean equals the actual iterated distance integral. -/
theorem ConjugateHeatFlow.meanDistance_eq_integral_integral
    (μ : F.ConjugateHeatFlow) (t : I) (hfin : μ.variance t ≠ ∞) :
    μ.meanDistance t = ∫ x : F.Slice t, ∫ y : F.Slice t, dist x y
      ∂(μ.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t)) :=
  metricMeanDistance_toReal_eq_integral_integral _ _
    (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ hfin)

/-- The independent mean distance is nonnegative. -/
theorem ConjugateHeatFlow.meanDistance_nonneg (μ : F.ConjugateHeatFlow) (t : I) :
    0 ≤ μ.meanDistance t := ENNReal.toReal_nonneg

/-- Finite self-variance bounds the independent mean by its square root. -/
theorem ConjugateHeatFlow.meanDistance_le_sqrt_variance
    (μ : F.ConjugateHeatFlow) (t : I) (hfin : μ.variance t ≠ ∞) :
    μ.meanDistance t ≤ Real.sqrt (μ.variance t).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
    (metricMeanDistance_le_sqrt_metricVariance
      (μ.probability t : Measure (F.Slice t)) (μ.probability t))
  simpa only [ConjugateHeatFlow.meanDistance, ConjugateHeatFlow.variance,
    ← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow] using h

/-- The original real mean obeys the one-sided concentration modulus; finite terminal
self-variance suffices. -/
theorem ConjugateHeatFlow.meanDistance_le_add
    (μ : F.ConjugateHeatFlow) {H : NNReal} (hF : F.IsHConcentrated H)
    (s t : I) (hst : s ≤ t) (hfin : μ.variance t ≠ ∞) :
    μ.meanDistance s ≤ μ.meanDistance t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) :=
  μ.metricMeanDistance_toReal_le_add F hF μ s t hst hfin
end Bamler.MetricFlow
