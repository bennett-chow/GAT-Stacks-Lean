/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic
import RicciFlow.MeasureTheory.MetricVariance.Moments
/-! # Finite first moments from actual self-variance -/
universe u v w q a
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory
/-- Finite self-variance gives a finite first moment about every actual center. -/
theorem lintegral_edist_ne_top_of_metricVariance_self_ne_top
    {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : metricVariance ν ν ≠ ∞) (y₀ : Y) :
    (∫⁻ y, edist y y₀ ∂ν) ≠ ∞ := by
  have h := metricMeanDistance_ne_top_of_metricVariance_ne_top (Measure.dirac y₀) ν
    (metricVariance_dirac_left_ne_top_of_self_ne_top ν hν y₀)
  simpa only [metricMeanDistance, lintegral_dirac, edist_comm] using h
end MeasureTheory
