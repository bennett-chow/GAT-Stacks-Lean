/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Quotient
import RicciFlow.MeasureTheory.GromovWassersteinP.Support
import RicciFlow.MeasureTheory.GromovWassersteinP.Completeness

/-!
# The complete extended metric space `(𝕄, d_{GW_p})`

Journal Theorem 2.14 for every real exponent `1 ≤ p`. Complete separable
metric probability spaces modulo support isometry carry the
Gromov–`W_p`–Wasserstein distance as an extended metric, and this extended
metric space is complete. The extended metric and completeness are inherited
from Mathlib's separation quotient of the complete extended pseudometric space
`GromovWassersteinP p`; journal Proposition 2.11 identifies the quotient
relation with support isometry.

The identification does not depend on the exponent, so the classes are the
journal's single set `𝕄`: the quotient is in canonical bijection with the
Gromov–`W_1`–Wasserstein quotient `MetricMeasureSpace`.
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory

/-- Complete separable metric probability spaces modulo support isometry, with
the Gromov–`W_p`–Wasserstein distance. The identification with support isometry
is proved below; the extended metric and completeness are inherited from
Mathlib's separation quotient. -/
abbrev MetricMeasureSpaceP (p : ℝ) [Fact (1 ≤ p)] :=
  SeparationQuotient (GromovWassersteinP.{u} p)

namespace MetricMeasureSpaceP

variable {p : ℝ} [Fact (1 ≤ p)]

/-- The metric-measure class of a probability on a complete separable space. -/
noncomputable def ofProbabilityMeasure {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : MetricMeasureSpaceP.{u} p :=
  SeparationQuotient.mk (GromovWassersteinP.ofProbabilityMeasure μ)

/-- Every class is represented by a complete separable metric probability
space. -/
theorem exists_eq_ofProbabilityMeasure (x : MetricMeasureSpaceP.{u} p) :
    ∃ X : MetricProbabilitySpace.{u}, x = ofProbabilityMeasure X.probability := by
  obtain ⟨⟨X⟩, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨X, rfl⟩

/-- Distance between classes is the original common-embedding `p`-transport
infimum. -/
theorem edist_ofProbabilityMeasure {X Y : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    edist (ofProbabilityMeasure (p := p) μ) (ofProbabilityMeasure (p := p) ν) =
      gromovWasserstein p μ ν :=
  SeparationQuotient.edist_mk _ _

/-- Two representatives define the same class exactly when their supports
are measure-preservingly isometric. -/
theorem ofProbabilityMeasure_eq_iff {X Y : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ofProbabilityMeasure (p := p) μ = ofProbabilityMeasure (p := p) ν ↔
      HasIsometricSupport μ ν := by
  rw [← edist_eq_zero, edist_ofProbabilityMeasure]
  exact gromovWasserstein_eq_zero_iff_hasIsometricSupport Fact.out μ ν

/-- Every Gromov–`W_p`–Wasserstein Cauchy sequence of metric-measure classes
converges. -/
theorem exists_limit_of_cauchy (s : ℕ → MetricMeasureSpaceP.{u} p) (hs : CauchySeq s) :
    ∃ L, Tendsto s atTop (𝓝 L) := cauchySeq_tendsto_of_complete hs

/-- **Journal Theorem 2.14.** For every real `1 ≤ p`, the space of metric-measure
classes with the Gromov–`W_p`–Wasserstein distance is a complete extended
metric space: distinct classes have positive, possibly infinite, distance, and
every Cauchy sequence converges. -/
theorem completeSpace : CompleteSpace (MetricMeasureSpaceP.{u} p) := inferInstance

/-- Zero distance between classes forces equality; this is the metric part of
journal Theorem 2.14. -/
theorem eq_of_edist_eq_zero {x y : MetricMeasureSpaceP.{u} p} (h : edist x y = 0) : x = y :=
  edist_eq_zero.mp h

/-- The classes for the exponent `p` are the classes for the exponent one: the
set `𝕄` does not depend on the exponent. -/
noncomputable def equivMetricMeasureSpace : MetricMeasureSpaceP.{u} p ≃ MetricMeasureSpace.{u} :=
  Quotient.congr
    ⟨GromovWassersteinP.toMetricProbabilitySpace, GromovWassersteinP.ofMetricProbabilitySpace,
      fun _ => rfl, fun _ => rfl⟩
    fun X Y => by
      change Inseparable X Y ↔ Inseparable X.toMetricProbabilitySpace Y.toMetricProbabilitySpace
      rw [EMetric.inseparable_iff, EMetric.inseparable_iff, GromovWassersteinP.edist_eq,
        MetricProbabilitySpace.edist_eq,
        gromovWasserstein_eq_zero_iff_hasIsometricSupport Fact.out,
        gromovWassersteinOne_eq_zero_iff_hasIsometricSupport]

/-- The exponent-independence bijection sends each `p`-class to the
first-moment class of the same representative. -/
@[simp] theorem equivMetricMeasureSpace_ofProbabilityMeasure {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    equivMetricMeasureSpace (ofProbabilityMeasure (p := p) μ) =
      MetricMeasureSpace.ofProbabilityMeasure μ := rfl

end MetricMeasureSpaceP

end MeasureTheory
