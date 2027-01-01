/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Statements
import RicciFlow.Geometry.Flow.RicciFlow.SolutionInterval
import RicciFlow.Geometry.Flow.RicciFlow.CompactBounds

/-! # Actual solution geometry for the curvature-volume interface -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}
open DifferentialGeometry.PDE.RicciFlow

/-- The receiver and provider use the same full curvature tensor norm. -/
theorem curvatureNorm_solution
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) :
    curvatureNorm (S.base.metric t) x =
      Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) := by
  rfl

/-- Closed receiving data supplies completeness and one curvature bound on
the whole actual slab, including both faces. The bound may depend on the flow. -/
theorem complete_bounded_of_closed_solution [I.Boundaryless] [CompactSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn S.base.metric (Icc a b))
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    (∀ t ∈ Icc a b, RiemannianMetricComplete (S.base.metric t)) ∧
      UniformCurvatureBound S.base.metric (Icc a b) :=
  ⟨fun t _ => RiemannianMetricComplete.of_compact (S.base.metric t),
    (hS.isRicciFlowOn_Icc hg hslab hreg).exists_uniform_curvature_bound_of_compact hab⟩

end RicciFlow.Pseudolocality
