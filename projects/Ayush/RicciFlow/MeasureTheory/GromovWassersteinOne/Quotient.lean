/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Support
import RicciFlow.MeasureTheory.GromovWassersteinOne.Completeness

/-!
# The complete extended metric space of metric-measure classes
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory
/-- Complete separable metric probability spaces modulo support isometry.
The identification with support isometry is proved below; the extended metric
and completeness are inherited from Mathlib's separation quotient. -/
abbrev MetricMeasureSpace := SeparationQuotient MetricProbabilitySpace.{u}
namespace MetricMeasureSpace
/-- The metric-measure class of a probability on a complete separable space. -/
noncomputable def ofProbabilityMeasure {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : MetricMeasureSpace :=
  SeparationQuotient.mk (MetricProbabilitySpace.ofProbabilityMeasure μ)

/-- Distance between classes is the original common-embedding transport infimum. -/
theorem edist_ofProbabilityMeasure {X Y : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    edist (ofProbabilityMeasure μ) (ofProbabilityMeasure ν) = gromovWassersteinOne μ ν :=
  SeparationQuotient.edist_mk _ _

/-- Two representatives define the same class exactly when their supports
are measure-preservingly isometric. -/
theorem ofProbabilityMeasure_eq_iff {X Y : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ofProbabilityMeasure μ = ofProbabilityMeasure ν ↔ HasIsometricSupport μ ν := by
  rw [← edist_eq_zero, edist_ofProbabilityMeasure]
  exact gromovWassersteinOne_eq_zero_iff_hasIsometricSupport μ ν

/-- Every Gromov–Wasserstein Cauchy sequence of metric-measure classes converges.
This is the p = 1 case of Bamler's journal Theorem 2.14. -/
theorem exists_limit_of_cauchy (s : ℕ → MetricMeasureSpace) (hs : CauchySeq s) :
    ∃ L, Tendsto s atTop (𝓝 L) := cauchySeq_tendsto_of_complete hs

end MetricMeasureSpace
end MeasureTheory
