/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Geometry.Curvature.ScalarGradientNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # Scalar gradient from the actual first curvature derivative -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The original first curvature-derivative bound controls the actual squared
scalar gradient, with a dimension-only factor. -/
theorem scalar_gradient_le_of_curvDerivNorm_le
    (g : SmoothRiemannianMetric I M) (x : M) {B : ℝ}
    (hB : curvDerivNorm 1 g x ≤ B) :
    g.inner x (gradientFun g (metricScalarAt g) x)
      (gradientFun g (metricScalarAt g) x) ≤ (Module.finrank ℝ E : ℝ) ^ 6 * B ^ 2 := by
  have hsq : curvDerivNormSq 1 g x ≤ B ^ 2 := by
    have hn : 0 ≤ curvDerivNormSq 1 g x := normSq0S_nonneg _ _ _ _
    have hs := Real.sq_sqrt hn
    change Real.sqrt (curvDerivNormSq 1 g x) ≤ B at hB
    nlinarith [Real.sqrt_nonneg (curvDerivNormSq 1 g x)]
  apply (scalar_gradient_normSq_le_nablaRm g x).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [curvDerivNormSq, curvCovDeriv_normSq_eq] using hsq

end RicciFlow.Geometry.Curvature
