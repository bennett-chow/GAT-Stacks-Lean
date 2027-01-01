/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.NilpotentIntegration
import RicciFlow.Geometry.LieGroup.HomCovering

/-! # An actual simply connected nilpotent covering group

We integrate the given group's canonical tangent algebra, then integrate the
inverse of the constructed tangent equivalence. Its actual differential is
that equivalence, so the resulting homomorphism is a surjective covering.
The original coefficient model is retained as the target of the exact tangent
identification; no comparison of unrelated model norms is asserted.
-/

noncomputable section
open Manifold LieAlgebra
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [I.Boundaryless] [T2Space G] [PreconnectedSpace G]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A connected Hausdorff finite-dimensional real Lie group with nilpotent
canonical tangent algebra is covered by an actual simply connected nilpotent
Lie group. The covering homomorphism and its exact identity differential are
constructed, rather than supplied as hypotheses. -/
theorem exists_simplyConnected_nilpotent_cover
    [LieRing.IsNilpotent (GroupLieAlgebra I G)] :
    ∃ s : OrderedIntegration (GroupLieAlgebra I G),
      Group.IsNilpotent s.Group ∧ SimplyConnectedSpace s.Group ∧
      ∃ p : s.Group →* G, ContMDiff s.model I ∞ p ∧
        IsLocalDiffeomorph s.model I ∞ p ∧ Function.Surjective p ∧ IsCoveringMap p ∧
        ∀ v : GroupLieAlgebra s.model s.Group,
          homTangentMap (I := s.model) (I' := I) p v = s.tangentEquiv.symm v := by
  obtain ⟨s, hnil, hsc⟩ := exists_nilpotent_orderedIntegration (L := GroupLieAlgebra I G)
  let : LieGroup s.model (minSmoothness ℝ 3) s.Group :=
    LieGroup.of_le (n := ∞) (by simp)
  let p : s.Group →* G := s.coordinates.integrateHom s.tangentEquiv.symm.toLieHom
  have hp : ContMDiff s.model I ∞ p := s.coordinates.contMDiff_integrateHom _
  let A : s.Model ≃L[ℝ] E := s.tangentEquiv.symm.toLinearEquiv.toContinuousLinearEquiv
  have hd : homTangentMap (I := s.model) (I' := I) p = A.toContinuousLinearMap := by
    ext v
    exact s.coordinates.homTangentMap_integrateHom _ v
  obtain ⟨hsurj, hcov⟩ := surjective_isCoveringMap_of_homTangentMap_equiv p hp A hd
  refine ⟨s, hnil, hsc, p, hp, isLocalDiffeomorph_of_homTangentMap_equiv p hp A hd,
    hsurj, hcov, ?_⟩
  intro v
  exact s.coordinates.homTangentMap_integrateHom _ v

end LieGroup
