/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorNormalization

/-! # Hamilton's curvature-operator units in dimension three

These statements expose the eigenvalue and trace normalizations already proved in
DifferentialGeometry revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
-/

set_option autoImplicit false

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.OperatorPlaneNormalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Doubling a three-dimensional curvature matrix doubles all three ordered eigenvalues. -/
theorem hamiltonOperator_ordered_eigenvalues
    (x : M) (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (T : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (traceNormalizedCurvatureOperatorMatrixAt_isHermitian (I := I) x basis T).eigenvalues₀ =
      (2 : ℝ) • orderedSectionalCurvaturesAt (I := I) x basis T := by
  exact traceNormalizedCurvatureOperatorMatrixAt_eigenvalues x basis T

/-- In an orthonormal frame, the last entry is twice the intrinsic least eigenvalue. -/
theorem hamiltonOperator_least_eigenvalue
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (T : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (traceNormalizedCurvatureOperatorMatrixAt_isHermitian (I := I) x basis T).eigenvalues₀ 2 =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) g x T := by
  exact traceNormalizedCurvatureOperatorMatrixAt_least_eigenvalue g x basis horth T

/-- For the curvature of the actual metric this doubled matrix has trace equal to scalar curvature. -/
theorem hamiltonMetricOperator_trace
    [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold I 2 M] [IsManifold I 3 M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis) :
    (traceNormalizedMetricCurvatureOperatorMatrixAt (I := I) g x basis).trace =
      metricScalarAt (I := I) g x := by
  exact traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt g x basis horth

end RicciFlow.OperatorPlaneNormalization
