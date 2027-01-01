/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ParametricOpenSection

/-!
# Lower semicontinuity of the mass of an open moving section
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure

/-- The mass of a section of an open subset of probability-space times the base space
is lower semicontinuous in the probability measure. -/
theorem lowerSemicontinuous_measure_open_section {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set (ProbabilityMeasure X × X)} (hU : IsOpen U) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X =>
      (μ : Measure X) {x | (μ, x) ∈ U}) :=
  lowerSemicontinuous_measure_parametric_open_section continuous_id hU
end MeasureTheory.ProbabilityMeasure
