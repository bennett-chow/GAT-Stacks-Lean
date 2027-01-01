/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Actual curvature norm conversions for kernel and rigidity consumers -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The zeroth curvature-derivative norm is the actual Riemann tensor norm. -/
theorem curvDerivNorm_zero_eq_sqrt_normSq (g : SmoothRiemannianMetric I M) (x : M) :
    curvDerivNorm 0 g x = Real.sqrt (normSq0S g x 4 (metricRm04At g x)) := by
  have h0 : curvCovDeriv (I := I) (M := M) g 0 = metricRm04 g := rfl
  rw [curvDerivNorm, curvDerivNormSq, h0, metricRm04_apply]

/-- A bound for the original zeroth curvature norm bounds the actual squared
Riemann norm used in the local Harnack identity and terminal rigidity. -/
theorem normSqRm_le_sq_of_curvDerivNorm_le (g : SmoothRiemannianMetric I M)
    (x : M) {C : ℝ} (hC : curvDerivNorm 0 g x ≤ C) :
    normSq0S g x 4 (metricRm04At g x) ≤ C ^ 2 := by
  rw [curvDerivNorm_zero_eq_sqrt_normSq] at hC
  have hn := Real.sqrt_nonneg (normSq0S g x 4 (metricRm04At g x))
  have hs := Real.sq_sqrt (normSq0S_nonneg g x 4 (metricRm04At g x))
  nlinarith

/-- The actual scalar curvature is bounded by the original zeroth curvature
norm with an explicit dimension-only factor. -/
theorem abs_scalar_le_curvDerivNorm (g : SmoothRiemannianMetric I M) (x : M) :
    |metricScalarAt g x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * curvDerivNorm 0 g x := by
  rw [curvDerivNorm_zero_eq_sqrt_normSq]
  exact scalar_abs_le_rm g x

end RicciFlow.Geometry.Curvature
