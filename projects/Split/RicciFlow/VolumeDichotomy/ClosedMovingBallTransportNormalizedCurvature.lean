/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportNormalize
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # Actual curvature norm under the strip normalization -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Undoing parabolic normalization contributes exactly the inverse scale to
curvature. This identity is for the genuine intrinsic norm. -/
theorem closedMovingBall_normalized_curvature_norm
    (c : ℝ) (hc : 0 < c) (Φ : M ≃ₘ⟮I, I⟯ M)
    (h : SmoothRiemannianMetric I M) (x : M) :
    curvDerivNorm 0 (closedMovingBallNormalizeMetric c hc Φ h) x =
      c * curvDerivNorm 0 h (Φ.symm x) := by
  unfold closedMovingBallNormalizeMetric
  rw [curvDerivNorm_scaleMetric,
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.curvDerivNorm_pullbackMetricCross]
  simp only [pow_zero, mul_one, div_inv_eq_mul, mul_comm]

end RicciFlow.VolumeDichotomy
