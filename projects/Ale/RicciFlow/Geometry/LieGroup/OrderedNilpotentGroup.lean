/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SimplyConnectedNilpotentGroup
import RicciFlow.Geometry.LieGroup.SolvableIntegration
import RicciFlow.Geometry.LieGroup.InfranilPresentation

/-! # Forgetting integration coordinates without changing the actual group

The constructed ordered integration supplies an ordinary simply connected
nilpotent Lie group once its actual group nilpotence is proved. Its model,
group and all smooth structures remain definitionally unchanged.
-/

noncomputable section
open scoped Manifold ContDiff
universe u
namespace LieAlgebra.OrderedIntegration
variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

/-- Forget the auxiliary ordered coordinates, retaining the literal model and
group. Actual group nilpotence is required, rather than inferred by definition. -/
def toSimplyConnectedNilpotentGroup (s : OrderedIntegration L) [Group.IsNilpotent s.Group] :
    LieGroup.SimplyConnectedNilpotentGroup.{u} where
  Model := s.Model
  Chart := s.Chart
  model := s.model
  Group := s.Group

/-- Forgetting the coordinates preserves the actual dimension of the integrated
algebra. -/
theorem finrank_toSimplyConnectedNilpotentGroup
    (s : OrderedIntegration L) [Group.IsNilpotent s.Group] :
    Module.finrank ℝ s.toSimplyConnectedNilpotentGroup.Model = Module.finrank ℝ L :=
  s.finrank_model

private local instance (s : OrderedIntegration L) : LocallyCompactSpace s.Group := by
  let _ : LocallyCompactSpace s.Chart := s.model.locallyCompactSpace
  exact ChartedSpace.locallyCompactSpace s.Chart s.Group

/-- A produced affine presentation has a classical simply connected nilpotent
group witness of the same dimension, with no ordered-coordinate data in the
conclusion and no change to the actual presentation. -/
theorem exists_infranil_group
    (s : OrderedIntegration L) [Group.IsNilpotent s.Group]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    (P : LieGroup.InfranilPresentation s.model s.Group I M) :
    ∃ N : LieGroup.SimplyConnectedNilpotentGroup.{u},
      Module.finrank ℝ N.Model = Module.finrank ℝ L ∧
        Nonempty (LieGroup.InfranilPresentation N.model N.Group I M) :=
  ⟨s.toSimplyConnectedNilpotentGroup, s.finrank_toSimplyConnectedNilpotentGroup, ⟨P⟩⟩

end LieAlgebra.OrderedIntegration
