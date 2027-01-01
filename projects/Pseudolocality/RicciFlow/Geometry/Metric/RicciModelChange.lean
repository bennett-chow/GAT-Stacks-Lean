/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci

/-! # Actual local Ricci lower bounds under a linear model change -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Changing the manifold model by a continuous linear equivalence preserves
the same actual local Ricci lower bound on the same underlying set. -/
theorem modelChangeMetric_ricci_lower (e : E ≃L[ℝ] F)
    (g : SmoothRiemannianMetric I M) {S : Set M} {κ : ℝ}
    (hRic : ricciBoundedBelowOn g S κ) :
    letI := boundaryless_modelChange (I := I) e
    ricciBoundedBelowOn (modelChangeMetric e g) S κ := by
  let := boundaryless_modelChange (I := I) e
  intro x hx v
  change κ * (Diffeomorph.pullbackMetricCross g
    (e.toTransContinuousLinearEquiv I M).symm).inner x v v ≤
      ricciTensor (Diffeomorph.pullbackMetricCross g
        (e.toTransContinuousLinearEquiv I M).symm) x v v
  rw [Diffeomorph.pullbackMetricCross_inner, ricciTensor_pullbackMetricCross]
  exact hRic x hx _

end RicciFlow.Geometry.Metric
