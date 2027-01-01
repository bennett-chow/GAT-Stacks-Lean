/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Basic

/-!
# Complete separable metric probability spaces

The bundled space has the Gromov–Wasserstein extended pseudometric. This file
makes no identification of zero-distance pairs with support isometries.
-/

open MeasureTheory ProbabilityMeasure TopologicalSpace
open scoped ENNReal Topology

universe u

namespace MeasureTheory
/-- A complete separable metric space with a Borel probability measure.
The measure need not have full support. Gromov–Wasserstein distance therefore
provides a pseudometric until zero-distance pairs are identified. -/
structure MetricProbabilitySpace where
  /-- The underlying carrier. -/
  Space : Type u
  metric : MetricSpace Space
  complete : CompleteSpace Space
  separable : SeparableSpace Space
  measurableSpace : MeasurableSpace Space
  borelSpace : BorelSpace Space
  /-- The normalized Borel measure. -/
  probability : ProbabilityMeasure Space
attribute [instance] MetricProbabilitySpace.metric MetricProbabilitySpace.complete
  MetricProbabilitySpace.separable MetricProbabilitySpace.measurableSpace
  MetricProbabilitySpace.borelSpace
namespace MetricProbabilitySpace
/-- Bundle a probability measure on a complete separable metric space. -/
def ofProbabilityMeasure {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : MetricProbabilitySpace :=
  ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ⟩
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace MetricProbabilitySpace where
  edist X Y := gromovWassersteinOne X.probability Y.probability
  edist_self X := gromovWassersteinOne_self X.probability
  edist_comm X Y := gromovWassersteinOne_comm X.probability Y.probability
  edist_triangle X Y Z := gromovWassersteinOne_triangle X.probability Y.probability Z.probability
/-- The bundled extended distance is the common-embedding transport infimum. -/
theorem edist_eq (X Y : MetricProbabilitySpace) :
    edist X Y = gromovWassersteinOne X.probability Y.probability := rfl
/-- Bundling preserves the Gromov–Wasserstein distance of the input measures. -/
theorem edist_ofProbabilityMeasure {X Y : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    edist (ofProbabilityMeasure μ) (ofProbabilityMeasure ν) = gromovWassersteinOne μ ν := rfl
end MetricProbabilitySpace
end MeasureTheory
