/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Analysis.Parabolic.BoundRadiusSpatial
/-! # Spatial comparison for the actual curvature radius -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Spatial comparison of the actual two-sided curvature radius, including infinity. -/
theorem curvatureRadius_le_add_riemannianEDistOf {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (x y : M) (t : ℝ) :
    curvatureRadius S x t ≤ curvatureRadius S y t + riemannianEDistOf (S.base.metric t) x y :=
  parabolicBoundRadius_le_add_dist (fun t => riemannianEDistOf_triangle (S.base.metric t)) x y t
end DifferentialGeometry.PDE.RicciFlow
