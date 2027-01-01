/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The solution contract from an actual nondegenerate interval flow

An admitted nondegenerate closed interval makes an order-connected
original carrier uniquely differentiable. The actual Ricci law then
produces the full analytic solution contract on that original carrier.
No separate unique-differentiability or solution premise is needed.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Actual Ricci geometry on an order-connected time carrier produces
the solution contract as soon as one positive-length closed interval
is admitted. The supplied solution's actual metric is retained. -/
theorem IsRicciFlowOn.isSolutionOn_of_ordConnected
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hflow : IsRicciFlowOn S.base.metric D.carrier)
    (hinterval : OrdConnected D.carrier)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ D.carrier) :
    IsSolutionOn S := by
  have hopen : Ioo a b ⊆ interior D.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hsub)
  have hnonempty : (interior D.carrier).Nonempty :=
    (nonempty_Ioo.mpr hab).mono hopen
  exact hflow.isSolutionOn (uniqueDiffOn_convex hinterval.convex hnonempty)

end RicciFlow.Geometry.Flow
