/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison

/-!
# Receiving a Ricci solution on its physical closed slab

The equation at each endpoint follows from the solution's continuity and its
interior equation. No Ricci-flow continuation outside the slab is required.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Flow
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

/-- The receiving solution gives the provider's actual flow predicate, with
within-slab equations at both faces and the same local metric extensions. -/
theorem IsSolutionOn.isRicciFlowOn_Icc
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {a b : ℝ} (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn
      S.base.metric (Icc a b))
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    IsRicciFlowOn S.base.metric (Icc a b) :=
  ⟨hg, metricPDE_Icc S hS hslab hreg⟩

end DifferentialGeometry.PDE.RicciFlow
