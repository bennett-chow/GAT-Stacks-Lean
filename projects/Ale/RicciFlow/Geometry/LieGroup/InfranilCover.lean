/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InfranilPresentation

/-! # The bounded normal nilmanifold cover of an infranil presentation

The source is the literal quotient by the actual discrete translation
subgroup. The finite quotient group acts by the canonical conjugated smooth
deck action. Both its order and every covering degree retain the exact
holonomy order, hence the given bound on translation index.
-/

noncomputable section
open Manifold SemidirectProduct MulAction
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

private local instance : ContinuousConstSMul P.affineGroup N :=
  ContMDiffConstSMul.continuousConstSMul (I := I) ∞
private local instance : (translationKernel P.affineGroup).FiniteIndex :=
  Subgroup.finiteIndex_ker (rightHom.comp P.affineGroup.subtype)
private local instance : ContinuousConstSMul (translationKernel P.affineGroup) N :=
  ⟨fun a => continuous_const_smul (a : P.affineGroup)⟩
private local instance : ContMDiffConstSMul I ∞ (translationKernel P.affineGroup) N :=
  ⟨fun a => contMDiff_const_smul (I := I) (n := ∞) (a : P.affineGroup)⟩
private local instance : ContMDiffConstSMul I ∞ (translationSubgroup P.affineGroup) N :=
  ⟨fun a => contMDiff_mul_left (I := I) (n := ∞) (a := (a : N))⟩
private local instance : ContinuousConstSMul (translationSubgroup P.affineGroup) N :=
  ContMDiffConstSMul.continuousConstSMul (I := I) ∞

/-- An index bound gives the actual connected compact nilmanifold as a smooth
finite normal cover, with the same presentation on every representative.
The actual deck group and every fiber have precisely the holonomy order. -/
theorem exists_bounded_normal_nilmanifold_cover {w : ℕ}
    (h : (translationKernel P.affineGroup).index ≤ w) :
    let : MulAction (P.affineGroup ⧸ translationKernel P.affineGroup)
        (orbitRel.Quotient (translationSubgroup P.affineGroup) N) :=
      (translationQuotientDiffeomorph I P.affineGroup).symm.toEquiv.mulAction
        (P.affineGroup ⧸ translationKernel P.affineGroup)
    DiscreteTopology (translationSubgroup P.affineGroup) ∧
      ConnectedSpace (orbitRel.Quotient (translationSubgroup P.affineGroup) N) ∧
      CompactSpace (orbitRel.Quotient (translationSubgroup P.affineGroup) N) ∧
      IsManifold I ∞ (orbitRel.Quotient (translationSubgroup P.affineGroup) N) ∧
      Finite (P.affineGroup ⧸ translationKernel P.affineGroup) ∧
      Nat.card (P.affineGroup ⧸ translationKernel P.affineGroup) = P.holonomyOrder ∧
      Nat.card (P.affineGroup ⧸ translationKernel P.affineGroup) ≤ w ∧
      ContMDiffConstSMul I ∞ (P.affineGroup ⧸ translationKernel P.affineGroup)
        (orbitRel.Quotient (translationSubgroup P.affineGroup) N) ∧
      ∃ π : orbitRel.Quotient (translationSubgroup P.affineGroup) N → M,
        IsLocalDiffeomorph I J ∞ π ∧
        IsQuotientCoveringMap π (P.affineGroup ⧸ translationKernel P.affineGroup) ∧
        (∀ y, Finite (π ⁻¹' {y}) ∧ Nat.card (π ⁻¹' {y}) = P.holonomyOrder ∧
          Nat.card (π ⁻¹' {y}) ≤ w) ∧
        ∀ x, π (Quotient.mk (orbitRel (translationSubgroup P.affineGroup) N) x) =
          P.diffeomorph (Quotient.mk (orbitRel P.affineGroup N) x) := by
  let : MulAction (P.affineGroup ⧸ translationKernel P.affineGroup)
      (orbitRel.Quotient (translationSubgroup P.affineGroup) N) :=
    (translationQuotientDiffeomorph I P.affineGroup).symm.toEquiv.mulAction
      (P.affineGroup ⧸ translationKernel P.affineGroup)
  have hcard : Nat.card (P.affineGroup ⧸ translationKernel P.affineGroup) =
      P.holonomyOrder :=
    (translationKernel P.affineGroup).index_eq_card.symm.trans P.translation_index
  have horder : P.holonomyOrder ≤ w := P.translation_index.symm.trans_le h
  have hsmooth : ContMDiffConstSMul I ∞
      (P.affineGroup ⧸ translationKernel P.affineGroup)
      (orbitRel.Quotient (translationSubgroup P.affineGroup) N) := by
    constructor
    intro a
    exact (translationQuotientDiffeomorph I P.affineGroup).contMDiff.comp
      ((contMDiff_const_smul (I := I) (n := ∞) a).comp
        (translationQuotientDiffeomorph I P.affineGroup).symm.contMDiff)
  obtain ⟨π, hlocal, hcover, hfiber, hrep⟩ := P.exists_nilmanifold_cover
  exact ⟨P.translation_lattice.1, inferInstance, P.translation_lattice.2, inferInstance,
    inferInstance, hcard, hcard.trans_le horder, hsmooth, π, hlocal, hcover,
    fun y => ⟨(hfiber y).1, (hfiber y).2, (hfiber y).2.trans_le horder⟩, hrep⟩

end LieGroup.InfranilPresentation
