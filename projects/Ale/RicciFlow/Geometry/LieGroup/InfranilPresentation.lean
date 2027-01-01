/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SmoothTranslationCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Nilpotent

/-! # Smooth infranil presentations and their actual nilmanifold covers

The presentation retains the actual affine subgroup and smooth quotient
identification. Finite linear holonomy is part of the data; discreteness and
cocompactness of its translation subgroup are consequences. No topology on
the full automorphism group, split extension, or ambient discreteness is used.
-/

noncomputable section
open Manifold SemidirectProduct MulAction
open scoped Manifold ContDiff
namespace LieGroup

/-- A compact manifold presented as a free proper smooth finite-holonomy
affine quotient of the specified simply connected nilpotent real Lie group.
The source group, coefficient model and quotient diffeomorphism are retained. -/
structure InfranilPresentation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [Group N] [LieGroup I ∞ N]
    [T2Space N] [LocallyCompactSpace N] [SimplyConnectedSpace N] [Group.IsNilpotent N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
    (M : Type*) [TopologicalSpace M] [ChartedSpace K M] [CompactSpace M] where
  /-- The actual affine subgroup, with the canonical faithful automorphism action. -/
  affineGroup : Subgroup (N ⋊[MonoidHom.id (MulAut N)] MulAut N)
  /-- Its actual linear holonomy image is finite. -/
  [finiteHolonomy : Finite (rightHom.comp affineGroup.subtype).range]
  /-- The actual action is properly discontinuous. -/
  [proper : ProperlyDiscontinuousSMul affineGroup N]
  /-- The actual affine action is free. -/
  [free : IsCancelSMul affineGroup N]
  /-- All actual affine transformations are smooth. -/
  [smooth : ContMDiffConstSMul I ∞ affineGroup N]
  /-- The specified manifold is the actual smooth affine quotient. -/
  diffeomorph :
    let _ : ContinuousConstSMul affineGroup N :=
      ContMDiffConstSMul.continuousConstSMul (I := I) ∞
    orbitRel.Quotient affineGroup N ≃ₘ⟮I, J⟯ M

attribute [instance] InfranilPresentation.finiteHolonomy InfranilPresentation.proper
  InfranilPresentation.free InfranilPresentation.smooth

namespace InfranilPresentation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Group N] [LieGroup I ∞ N]
  [T2Space N] [LocallyCompactSpace N] [SimplyConnectedSpace N] [Group.IsNilpotent N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [CompactSpace M]
  (P : InfranilPresentation I N J M)

private local instance : ContinuousConstSMul P.affineGroup N :=
  ContMDiffConstSMul.continuousConstSMul (I := I) ∞

private local instance : (translationKernel P.affineGroup).FiniteIndex := by
  constructor
  rw [translationKernel_index]
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

/-- The order of the actual finite linear holonomy image. -/
def holonomyOrder : ℕ := Nat.card (rightHom.comp P.affineGroup.subtype).range

/-- Linear holonomy has positive order, including the trivial-holonomy case. -/
theorem holonomyOrder_pos : 0 < P.holonomyOrder := Nat.card_pos

/-- The genuine translation index is exactly the order of the linear holonomy. -/
theorem translation_index :
    (translationKernel P.affineGroup).index =
      Nat.card (rightHom.comp P.affineGroup.subtype).range :=
  translationKernel_index P.affineGroup

/-- The actual translation subgroup is discrete and its literal left quotient
is compact. These are derived from the affine action and presentation. -/
theorem translation_lattice :
    DiscreteTopology (translationSubgroup P.affineGroup) ∧
      CompactSpace (orbitRel.Quotient (translationSubgroup P.affineGroup) N) := by
  let : IsTopologicalGroup N := topologicalGroup_of_lieGroup I ∞
  let : CompactSpace (orbitRel.Quotient P.affineGroup N) :=
    P.diffeomorph.toHomeomorph.symm.compactSpace
  exact ⟨discreteTopology_translationSubgroup P.affineGroup,
    compactSpace_translationQuotient P.affineGroup⟩

private local instance : ContinuousConstSMul (translationKernel P.affineGroup) N :=
  ⟨fun a => continuous_const_smul (a : P.affineGroup)⟩
private local instance : ContMDiffConstSMul I ∞ (translationKernel P.affineGroup) N :=
  ⟨fun a => contMDiff_const_smul (I := I) (n := ∞) (a : P.affineGroup)⟩
private local instance : ContMDiffConstSMul I ∞ (translationSubgroup P.affineGroup) N :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : N))⟩
private local instance : ContinuousConstSMul (translationSubgroup P.affineGroup) N :=
  ContMDiffConstSMul.continuousConstSMul (I := I) ∞

/-- The actual translation nilmanifold is a smooth finite normal cover of
the presented manifold. Its degree is exactly the holonomy order, and the
covering map uses the same group representatives and presentation map. -/
theorem exists_nilmanifold_cover :
    let : MulAction (P.affineGroup ⧸ translationKernel P.affineGroup)
        (orbitRel.Quotient (translationSubgroup P.affineGroup) N) :=
      (translationQuotientDiffeomorph I P.affineGroup).symm.toEquiv.mulAction
        (P.affineGroup ⧸ translationKernel P.affineGroup)
    ∃ π : orbitRel.Quotient (translationSubgroup P.affineGroup) N → M,
      IsLocalDiffeomorph I J ∞ π ∧
      IsQuotientCoveringMap π (P.affineGroup ⧸ translationKernel P.affineGroup) ∧
      (∀ y, Finite (π ⁻¹' {y}) ∧ Nat.card (π ⁻¹' {y}) = P.holonomyOrder) ∧
      ∀ x, π (Quotient.mk (orbitRel (translationSubgroup P.affineGroup) N) x) =
        P.diffeomorph (Quotient.mk (orbitRel P.affineGroup N) x) :=
  exists_smooth_translationCover I P.affineGroup P.diffeomorph.symm

end InfranilPresentation
end LieGroup
