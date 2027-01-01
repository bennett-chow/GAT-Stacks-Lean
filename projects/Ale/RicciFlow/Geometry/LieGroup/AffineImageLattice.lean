/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AffineImageQuotient
import RicciFlow.Geometry.LieGroup.AffineCover
import RicciFlow.Algebra.Group.AffineImage

/-! # The translation lattice of an actual developed affine image

A proper free source action and its actual equivariant development give a
discrete translation subgroup. Compactness of the original quotient and finite
linear holonomy give compactness of the actual translation quotient. No lattice
or cocompactness assumption is supplied on the target.
-/

noncomputable section
open Manifold SemidirectProduct MulAction
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [LocallyCompactSpace G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  {Γ : Type*} [Group Γ] [MulAction Γ N] [ProperlyDiscontinuousSMul Γ N]
  (σ : Γ →* G ⋊[MonoidHom.id (MulAut G)] MulAut G)
  (e : N ≃ₘ^1⟮J, I⟯ G) (heq : ∀ a x, e (a • x) = σ a • e x)

include e heq

/-- The pure translations in the actual affine image are discrete in the
original topology of the target Lie group. -/
theorem discreteTopology_translationSubgroup_affineImage :
    DiscreteTopology (translationSubgroup σ.range) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : ProperlyDiscontinuousSMul σ.range G :=
    properlyDiscontinuousSMul_affineImage σ e heq
  exact discreteTopology_translationSubgroup σ.range

variable [CompactSpace (orbitRel.Quotient Γ N)]

omit [LieGroup I ∞ G] [T2Space G] [LocallyCompactSpace G]
  [ProperlyDiscontinuousSMul Γ N] in
/-- Compactness passes from the original quotient to the quotient by the actual
affine image through the same equivariant homeomorphism. -/
theorem compactSpace_affineImageQuotient :
    CompactSpace (orbitRel.Quotient σ.range G) :=
  (e.toHomeomorph.orbitQuotientCongr
    σ.rangeRestrict σ.rangeRestrict_surjective heq).compactSpace

omit [T2Space G] [LocallyCompactSpace G] [ProperlyDiscontinuousSMul Γ N] in
/-- Finite linear image and compact original quotient produce the actual
cocompact discrete translation subgroup. -/
theorem compactSpace_translationSubgroup_affineImage [Finite (rightHom.comp σ).range]
    (hσ : ∀ a, ContMDiff I I ∞ (σ a).right) :
    CompactSpace (orbitRel.Quotient (translationSubgroup σ.range) G) := by
  let : ContMDiffConstSMul I ∞ σ.range G := contMDiffConstSMul_affineImage σ hσ
  let : ContinuousConstSMul σ.range G :=
    ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let : (translationKernel σ.range).FiniteIndex := translationKernel_range_finiteIndex σ
  let : CompactSpace (orbitRel.Quotient σ.range G) := compactSpace_affineImageQuotient σ e heq
  exact compactSpace_translationQuotient σ.range

end LieGroup
