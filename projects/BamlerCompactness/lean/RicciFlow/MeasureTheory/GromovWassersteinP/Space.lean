/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Space
import RicciFlow.MeasureTheory.GromovWassersteinP.Basic

/-!
# Metric probability spaces with the Gromov–`W_p`–Wasserstein pseudometric

A separate type records the Gromov–`W_p`–Wasserstein structure on complete
separable metric probability spaces, preserving the Gromov–`W_1`–Wasserstein
structure of `MetricProbabilitySpace`. For a real exponent `1 ≤ p` it is an
extended pseudometric space: the pseudometric part of journal
Proposition 2.11. Zero-distance pairs are identified in a separate quotient.
-/

open MeasureTheory ProbabilityMeasure TopologicalSpace
open scoped ENNReal Topology

universe u

namespace MeasureTheory

/-- Complete separable metric probability spaces with their
Gromov–`W_p`–Wasserstein structure. The type `MetricProbabilitySpace` retains
the Gromov–`W_1`–Wasserstein structure. -/
structure GromovWassersteinP (p : ℝ) where
  /-- Equip a metric probability space with the Gromov–`W_p`–Wasserstein
  structure. -/
  ofMetricProbabilitySpace ::
  /-- Forget the Gromov–`W_p`–Wasserstein structure. -/
  toMetricProbabilitySpace : MetricProbabilitySpace.{u}

namespace GromovWassersteinP

variable {p : ℝ}

/-- Points are determined by their underlying metric probability space. -/
@[ext] theorem ext {X Y : GromovWassersteinP.{u} p}
    (h : X.toMetricProbabilitySpace = Y.toMetricProbabilitySpace) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

/-- Bundle a probability measure on a complete separable metric space. -/
def ofProbabilityMeasure {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : GromovWassersteinP.{u} p :=
  ofMetricProbabilitySpace (MetricProbabilitySpace.ofProbabilityMeasure μ)

variable [Fact (1 ≤ p)]

/-- **Journal Proposition 2.11, pseudometric part.** For a real exponent
`1 ≤ p`, the Gromov–`W_p`–Wasserstein distance is an extended pseudometric on
complete separable metric probability spaces. -/
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (GromovWassersteinP.{u} p) where
  edist X Y := gromovWasserstein p X.toMetricProbabilitySpace.probability
    Y.toMetricProbabilitySpace.probability
  edist_self X := gromovWasserstein_self (zero_lt_one.trans_le Fact.out)
    X.toMetricProbabilitySpace.probability
  edist_comm X Y := gromovWasserstein_comm p X.toMetricProbabilitySpace.probability
    Y.toMetricProbabilitySpace.probability
  edist_triangle X Y Z := gromovWasserstein_triangle Fact.out
    X.toMetricProbabilitySpace.probability Y.toMetricProbabilitySpace.probability
    Z.toMetricProbabilitySpace.probability

/-- The bundled extended distance is the common-embedding `p`-transport
infimum. -/
theorem edist_eq (X Y : GromovWassersteinP.{u} p) :
    edist X Y = gromovWasserstein p X.toMetricProbabilitySpace.probability
      Y.toMetricProbabilitySpace.probability := rfl

/-- Bundling preserves the Gromov–`W_p`–Wasserstein distance of the input
measures. -/
theorem edist_ofProbabilityMeasure {X Y : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    edist (ofProbabilityMeasure (p := p) μ) (ofProbabilityMeasure (p := p) ν) =
      gromovWasserstein p μ ν := rfl

/-- The Gromov–`W_1`–Wasserstein distance of the underlying metric probability
spaces is at most their Gromov–`W_p`–Wasserstein distance. -/
theorem edist_toMetricProbabilitySpace_le (X Y : GromovWassersteinP.{u} p) :
    edist X.toMetricProbabilitySpace Y.toMetricProbabilitySpace ≤ edist X Y :=
  gromovWassersteinOne_le_gromovWasserstein Fact.out _ _

end GromovWassersteinP

end MeasureTheory
