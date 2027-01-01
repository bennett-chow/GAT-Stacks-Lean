/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.Quotient

/-! # Smooth identification of equivalent orbit relations

Free properly discontinuous smooth actions with the same orbit relation give
canonically diffeomorphic quotient manifolds. The map is induced by the identity
on the original manifold, with the existing quotient manifold structures.
-/

noncomputable section
open scoped Manifold ContDiff

namespace MulAction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [LocallyCompactSpace X]
  {G K : Type*} [Group G] [Group K] [MulAction G X] [MulAction K X]
  [ContinuousConstSMul G X] [ContMDiffConstSMul I ∞ G X]
  [ProperlyDiscontinuousSMul G X] [IsCancelSMul G X]
  [ContinuousConstSMul K X] [ContMDiffConstSMul I ∞ K X]
  [ProperlyDiscontinuousSMul K X] [IsCancelSMul K X]

/-- The identity on representatives induces a diffeomorphism of the actual quotients. -/
def orbitQuotientDiffeomorph (h : ∀ x y : X, orbitRel G X x y ↔ orbitRel K X x y) :
    orbitRel.Quotient G X ≃ₘ⟮I, I⟯ orbitRel.Quotient K X where
  toEquiv := Quotient.congrRight h
  contMDiff_toFun := by
    apply (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I (G := G)).contMDiff_of_comp_of_surjective Quotient.mk_surjective
    exact (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I (G := K)).contMDiff
  contMDiff_invFun := by
    apply (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I (G := K)).contMDiff_of_comp_of_surjective Quotient.mk_surjective
    exact (isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) I (G := G)).contMDiff

@[simp]
theorem orbitQuotientDiffeomorph_mk
    (h : ∀ x y : X, orbitRel G X x y ↔ orbitRel K X x y) (x : X) :
    orbitQuotientDiffeomorph I h (Quotient.mk'' x) = Quotient.mk'' x := rfl

end MulAction
