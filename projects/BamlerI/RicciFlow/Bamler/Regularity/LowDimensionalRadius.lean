/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-!
# Infinite curvature radius in dimensions zero and one

The Riemann tensor of every actual smooth metric vanishes in these
dimensions. The original two-sided curvature radius is consequently
infinite on any supplied time domain, independently of a flow equation,
compactness, connectedness or entropy.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Actual dimension at most one makes the original curvature radius
infinite. The metric curvature in `SolutionOn` is defined from its metric;
no Ricci equation, time admission or entropy hypothesis is needed. -/
theorem curvatureRadius_eq_top_of_finrank_le_one
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hdim : Module.finrank ℝ E ≤ 1) (x : M) (t : ℝ) :
    curvatureRadius S x t = ⊤ := by
  apply curvatureRadius_eq_top_of_flat S ?_ x t
  intro s _ y
  change metricRm04At (S.base.metric s) y = 0
  exact metricRm04At_eq_zero_of_finrank_le_one (S.base.metric s) hdim y

end DifferentialGeometry.PDE.RicciFlow
