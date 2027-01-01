/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Quotient
import RicciFlow.MeasureTheory.MetricVariance

/-!
# Bamler's controlled metric-measure class
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u

namespace Bamler.Compactness
/-- The variance and closed-ball mass-distribution bounds at scale `r`. -/
def HasVarianceMassBounds
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) (V : NNReal) (b : ℝ → ℝ) : Prop :=
  metricVariance (μ : Measure X) (μ : Measure X) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2) ∧
    ∀ δ ∈ Ioc (0 : ℝ) 1, (μ : Measure X)
      {x | (μ : Measure X) (closedBall x (δ * r)) < ENNReal.ofReal (b δ)} ≤ ENNReal.ofReal δ

/-- Metric-measure classes with a full-support representative satisfying the
variance and mass-distribution bounds. This uses the direct closed-ball
characterization of Bamler's class. -/
def metricMeasureClass (r : ℝ) (V : NNReal) (b : ℝ → ℝ) :
    Set MetricMeasureSpace.{u} :=
  {p | ∃ M : MetricProbabilitySpace.{u},
    (M.probability : Measure M.Space).IsOpenPosMeasure ∧
      HasVarianceMassBounds M.probability r V b ∧
      MetricMeasureSpace.ofProbabilityMeasure M.probability = p}

end Bamler.Compactness
