/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.MeanDistance
import RicciFlow.MeasureTheory.WassersteinOne.PrimalVariance
/-! # Independent mean distance and cross variance -/
open MeasureTheory.ProbabilityMeasure
open scoped ENNReal
namespace MeasureTheory

/-- The square root of cross variance differs from independent mean distance by at most
the two self-variance errors. This follows from the full Lemma 2.8 comparison. -/
theorem sqrt_variance_le_metricMeanDistance_add {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) ν ^ (1 / (2 : ℝ)) ≤
      metricMeanDistance (μ : Measure X) ν +
        metricVariance (μ : Measure X) μ ^ (1 / (2 : ℝ)) +
        metricVariance (ν : Measure X) ν ^ (1 / (2 : ℝ)) :=
  (metricVariance_rpow_half_le_wassersteinOnePrimal_add μ ν).trans
    (add_le_add (add_le_add (wassersteinOnePrimal_le_metricMeanDistance μ ν) le_rfl) le_rfl)

end MeasureTheory
