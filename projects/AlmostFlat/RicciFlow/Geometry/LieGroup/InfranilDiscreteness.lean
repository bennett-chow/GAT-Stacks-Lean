/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InfranilPresentation
import RicciFlow.Geometry.LieGroup.AffineSubgroup
import RicciFlow.Topology.GroupAction.DiscreteAffineSubgroup

/-! # The classical ambient discreteness of an infranil presentation

The actual affine subgroup is discrete in the ambient product topology for
every chosen topology on the automorphism factor. In particular this applies
to the usual smooth-automorphism topology. Every actual linear part and its
inverse are smooth, so the subgroup consists of genuine Lie-group affine
transformations. No discrete topology is imposed on the subgroup or on all
algebraic automorphisms, and no split extension is introduced.
-/

noncomputable section
open Manifold SemidirectProduct
open scoped Manifold ContDiff
namespace LieGroup.InfranilPresentation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Group N] [LieGroup I ∞ N]
  [T2Space N] [LocallyCompactSpace N] [SimplyConnectedSpace N] [Group.IsNilpotent N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [CompactSpace M]
  (P : InfranilPresentation I N J M)

/-- The actual affine subgroup is discrete in the induced product topology
for any chosen topology on the automorphism factor. This is a theorem about
the ambient topology, not an assignment of the discrete topology to the subgroup. -/
theorem discrete_affine_subgroup (t : TopologicalSpace (MulAut N)) :
    let _ := t
    DiscreteTopology P.affineGroup := by
  let _ := t
  let _ : ContinuousConstSMul P.affineGroup N :=
    ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  exact discreteTopology_affineSubgroup P.affineGroup

/-- Every linear part of the actual presentation is a smooth Lie-group
automorphism, with a smooth inverse supplied by the inverse affine element. -/
theorem smooth_linear_parts (a : P.affineGroup) :
    ContMDiff I I ∞ (a : N ⋊[MonoidHom.id (MulAut N)] MulAut N).right ∧
      ContMDiff I I ∞
        (((a : N ⋊[MonoidHom.id (MulAut N)] MulAut N).right)⁻¹ : MulAut N) :=
  ⟨contMDiff_linearPart_of_affineAction P.affineGroup a,
    contMDiff_linearPart_of_affineAction P.affineGroup a⁻¹⟩

end LieGroup.InfranilPresentation
