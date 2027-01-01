/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SimplyConnectedNilpotentGroup
import RicciFlow.Geometry.LieGroup.InfranilConverse

/-! # The classical infranil-manifold predicate and its almost-flat converse

Only an ordinary simply connected nilpotent Lie group and an actual affine
presentation appear in the predicate. The chosen presentation precedes all
metric tolerances, independently of any Lie-algebra integration construction.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
universe u
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

/-- A compact manifold is infranil when it has an actual finite-holonomy
affine presentation on a simply connected nilpotent real Lie group. -/
def IsInfranilManifold : Prop :=
  ∃ N : SimplyConnectedNilpotentGroup.{u}, Nonempty (InfranilPresentation N.model N.Group I M)

variable {I M} [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- Every infranil manifold admits almost-flat metrics at every positive
tolerance, using one actual presentation chosen independently of the tolerance. -/
theorem IsInfranilManifold.exists_almostFlat_metrics (h : IsInfranilManifold.{u} I M) :
    ∀ ε : ℝ, 0 < ε → ∃ g : SmoothRiemannianMetric I M, g.AlmostFlatBound ε := by
  obtain ⟨N, ⟨P⟩⟩ := h
  exact P.exists_almostFlat_metrics

end LieGroup
