/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WassersteinOne
import RicciFlow.MeasureTheory.MetricVarianceCenters

/-! # Actual Riemannian Wasserstein triangles and centered moments -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Symmetry with the actual metric kept explicit. -/
theorem riemannianWassersteinOne_comm (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) :
    riemannianWassersteinOne g μ ν = riemannianWassersteinOne g ν μ := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinOne_comm μ ν
/-- Finite real triangle inequality at one fixed actual metric. -/
theorem riemannianWassersteinOne_toReal_triangle (g : SmoothRiemannianMetric I M)
    (μ ν ξ : ProbabilityMeasure M) :
    (riemannianWassersteinOne g μ ξ).toReal ≤
      (riemannianWassersteinOne g μ ν).toReal + (riemannianWassersteinOne g ν ξ).toReal := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinOne_toReal_triangle μ ν ξ
/-- The actual Dirac transport distance is at most the centered root second moment. -/
theorem riemannianWassersteinOne_dirac_toReal_le_sqrt_secondMoment
    [FiniteDimensional ℝ E] (g : SmoothRiemannianMetric I M)
    (μ : ProbabilityMeasure M) (z : M) :
    (riemannianWassersteinOne g (Measure.dirac z).toProbabilityMeasure μ).toReal ≤
      Real.sqrt (∫ y, (riemannianEDistOf g z y).toReal ^ 2 ∂(μ : Measure M)) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := ProbabilityMeasure.wassersteinOne_toReal_le_sqrt_metricVariance
    (Measure.dirac z).toProbabilityMeasure μ
  rw [Measure.coe_toProbabilityMeasure, metricVariance_dirac_toReal_eq_integral_sq] at h
  exact h
end DifferentialGeometry

