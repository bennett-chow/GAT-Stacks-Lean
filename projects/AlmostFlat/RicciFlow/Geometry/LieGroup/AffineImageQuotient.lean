/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Group.AffineAction
import RicciFlow.Geometry.Manifold.EquivariantQuotient
import RicciFlow.Geometry.LieGroup.InvariantTangent

/-! # The quotient by the actual affine image

The actual global equivariant C¹ diffeomorphism transfers freeness and proper
discontinuity to the image subgroup in the genuine affine group. Its quotient
diffeomorphism uses the canonical quotient charts and preserves C¹ regularity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold SemidirectProduct
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [LocallyCompactSpace G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [T2Space N] [LocallyCompactSpace N]
  {Γ : Type*} [Group Γ] [MulAction Γ N]
  [ProperlyDiscontinuousSMul Γ N] [IsCancelSMul Γ N]
  [ContinuousConstSMul Γ N] [ContMDiffConstSMul J 1 Γ N]
  (σ : Γ →* G ⋊[MonoidHom.id (MulAut G)] MulAut G)
  (e : N ≃ₘ^1⟮J, I⟯ G) (heq : ∀ a x, e (a • x) = σ a • e x)
  (hσ : ∀ a, ContMDiff I I ∞ (σ a).right)

omit [LieGroup I ∞ G] [T2Space G] [LocallyCompactSpace G] [IsManifold J 1 N]
  [T2Space N] [LocallyCompactSpace N] [IsCancelSMul Γ N] [ContinuousConstSMul Γ N]
  [ContMDiffConstSMul J 1 Γ N] in
include heq in
/-- Proper discontinuity transfers to the actual affine image. -/
theorem properlyDiscontinuousSMul_affineImage : ProperlyDiscontinuousSMul σ.range G :=
  e.toHomeomorph.properlyDiscontinuousSMul_of_surjective_equivariant
    σ.rangeRestrict σ.rangeRestrict_surjective heq

omit [LieGroup I ∞ G] [T2Space G] [LocallyCompactSpace G] [IsManifold J 1 N]
  [T2Space N] [LocallyCompactSpace N] [ProperlyDiscontinuousSMul Γ N] [ContinuousConstSMul Γ N]
  [ContMDiffConstSMul J 1 Γ N] in
include heq in
/-- The actual affine image acts freely when the original action is free. -/
theorem isCancelSMul_affineImage : IsCancelSMul σ.range G :=
  e.toHomeomorph.isCancelSMul_of_surjective_equivariant
    σ.rangeRestrict σ.rangeRestrict_surjective heq

omit [LieGroup I ∞ G] [T2Space G] [LocallyCompactSpace G] [IsManifold J 1 N]
  [T2Space N] [LocallyCompactSpace N] [ProperlyDiscontinuousSMul Γ N] [IsCancelSMul Γ N]
  [ContMDiffConstSMul J 1 Γ N] in
include heq in
private theorem affineImageContinuous : ContinuousConstSMul σ.range G :=
  e.toHomeomorph.continuousConstSMul_of_surjective_equivariant
    σ.rangeRestrict σ.rangeRestrict_surjective heq

omit [T2Space G] [LocallyCompactSpace G] in
include hσ in
/-- Smoothness of the actual linear parts gives a smooth affine-image action. -/
theorem contMDiffConstSMul_affineImage : ContMDiffConstSMul I ∞ σ.range G := by
  constructor
  intro b
  obtain ⟨a, ha⟩ := b.property
  change ContMDiff I I ∞ (fun x : G => (b : G ⋊[MonoidHom.id (MulAut G)] MulAut G) • x)
  rw [← ha]
  change ContMDiff I I ∞ (fun x : G => (σ a).left * (σ a).right x)
  exact contMDiff_const.mul (hσ a)

/-- The actual quotient of the source is C¹ diffeomorphic to the quotient by
its actual affine image. Target proper discontinuity and freeness are proved
from the original action, rather than supplied as extra hypotheses. -/
def affineImageQuotientDiffeomorph :
    let : ProperlyDiscontinuousSMul σ.range G := properlyDiscontinuousSMul_affineImage σ e heq
    let : IsCancelSMul σ.range G := isCancelSMul_affineImage σ e heq
    let : ContinuousConstSMul σ.range G := affineImageContinuous σ e heq
    let : ContMDiffConstSMul I ∞ σ.range G := contMDiffConstSMul_affineImage σ hσ
    MulAction.orbitRel.Quotient Γ N ≃ₘ^1⟮J, I⟯ MulAction.orbitRel.Quotient σ.range G := by
  let : ProperlyDiscontinuousSMul σ.range G := properlyDiscontinuousSMul_affineImage σ e heq
  let : IsCancelSMul σ.range G := isCancelSMul_affineImage σ e heq
  let : ContinuousConstSMul σ.range G := affineImageContinuous σ e heq
  let : ContMDiffConstSMul I ∞ σ.range G := contMDiffConstSMul_affineImage σ hσ
  exact e.orbitQuotientCongr σ.rangeRestrict σ.rangeRestrict_surjective heq

/-- The quotient diffeomorphism is the one induced by the same actual development. -/
theorem affineImageQuotientDiffeomorph_mk (x : N) :
    affineImageQuotientDiffeomorph σ e heq hσ (Quotient.mk (MulAction.orbitRel Γ N) x) =
      Quotient.mk (MulAction.orbitRel σ.range G) (e x) := rfl

end LieGroup
