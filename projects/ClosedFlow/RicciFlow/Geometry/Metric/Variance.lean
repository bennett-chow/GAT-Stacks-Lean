/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.MeasureTheory.MetricVarianceComparison
/-!
# Variance

Canonical metric variance with an explicit Riemannian metric. Its finite real integral agrees
with the existing metricVariance definition.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry

namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical metric variance for the actual Riemannian distance. The metric
argument is explicit, so changing time slices never changes an ambient instance silently. -/
def riemannianMetricVariance (g : SmoothRiemannianMetric I M) (μ ν : Measure M) : ℝ≥0∞ :=
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  metricVariance μ ν

omit [FiniteDimensional ℝ E] in
theorem riemannianMetricVariance_eq_lintegral (g : SmoothRiemannianMetric I M)
    (μ ν : Measure M) :
    riemannianMetricVariance g μ ν = ∫⁻ x, ∫⁻ y, riemannianEDistOf g x y ^ 2 ∂ν ∂μ := rfl

theorem riemannianMetricVariance_eq_ofReal_integral_prod_sq
    (g : SmoothRiemannianMetric I M) (μ ν : ProbabilityMeasure M) :
    riemannianMetricVariance g (μ : Measure M) (ν : Measure M) =
      ENNReal.ofReal (∫ p : M × M, (riemannianEDistOf g p.1 p.2).toReal ^ 2
        ∂(μ : Measure M).prod (ν : Measure M)) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact metricVariance_eq_ofReal_integral_prod_sq μ ν

theorem riemannianMetricVariance_ne_top (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) :
    riemannianMetricVariance g (μ : Measure M) (ν : Measure M) ≠ ⊤ := by
  rw [riemannianMetricVariance_eq_ofReal_integral_prod_sq]
  exact ENNReal.ofReal_ne_top

theorem riemannianMetricVariance_toReal_eq_integral_prod_sq
    (g : SmoothRiemannianMetric I M) (μ ν : ProbabilityMeasure M) :
    (riemannianMetricVariance g (μ : Measure M) (ν : Measure M)).toReal =
      ∫ p : M × M, (riemannianEDistOf g p.1 p.2).toReal ^ 2
        ∂(μ : Measure M).prod (ν : Measure M) := by
  rw [riemannianMetricVariance_eq_ofReal_integral_prod_sq,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))]
end DifferentialGeometry
