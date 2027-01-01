/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.VectorAutomorphism
import RicciFlow.Geometry.LieGroup.SemidirectTangent
import RicciFlow.Algebra.Lie.CodimensionOne

/-! # Actual integration of a vector algebra extended by a line

For an abelian finite-dimensional real Lie algebra and any derivation, the
operator exponential constructs the action and the actual semidirect Lie
group. Its canonical tangent Lie algebra is the prescribed algebraic
semidirect sum. No smooth action or tangent-bracket identification is input.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup

namespace LieDerivation
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsLieAbelian L] [c : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := c.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual semidirect group defined by the exponential of the derivation. -/
abbrev vectorSemidirectGroup (D : LieDerivation ℝ L L) :=
  Multiplicative L ⋊[Multiplicative.expLinearAction D.toLinearMap.toContinuousLinearMap]
    Multiplicative ℝ

instance instLieGroupVectorSemidirect (D : LieDerivation ℝ L L) :
    LieGroup (𝓘(ℝ, L).prod 𝓘(ℝ, ℝ)) ∞ D.vectorSemidirectGroup :=
  SemidirectProduct.lieGroup_of_contMDiff _ _ _ (Multiplicative.contMDiff_expLinearAction _)

private local instance (D : LieDerivation ℝ L L) :
    LieGroup (𝓘(ℝ, L).prod 𝓘(ℝ, ℝ)) (minSmoothness ℝ 3) D.vectorSemidirectGroup :=
  LieGroup.of_le (n := ∞) (by simp)

private def normalTangent (D : LieDerivation ℝ L L) :
    L →L[ℝ] GroupLieAlgebra (𝓘(ℝ, L).prod 𝓘(ℝ, ℝ)) D.vectorSemidirectGroup :=
  homTangentMap (I := 𝓘(ℝ, L)) (I' := 𝓘(ℝ, L).prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inl : Multiplicative L →* D.vectorSemidirectGroup)

private def lineTangent (D : LieDerivation ℝ L L) :
    ℝ →L[ℝ] GroupLieAlgebra (𝓘(ℝ, L).prod 𝓘(ℝ, ℝ)) D.vectorSemidirectGroup :=
  homTangentMap (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, L).prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inr : Multiplicative ℝ →* D.vectorSemidirectGroup)

omit [IsLieAbelian L] in
set_option backward.isDefEq.respectTransparency false in
private theorem normalTangent_lie (D : LieDerivation ℝ L L) (x y : L) :
    ⁅normalTangent D x, normalTangent D y⁆ = 0 := by
  have hab := LieGroup.isLieAbelian_of_isMulCommutative
    (I := 𝓘(ℝ, L)) (G := Multiplicative L)
  have h := homTangentMap_map_lie (I := 𝓘(ℝ, L))
    (I' := 𝓘(ℝ, L).prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inl : Multiplicative L →* D.vectorSemidirectGroup)
    (SemidirectProduct.contMDiff_inl _ _ _) x y
  rw [hab.trivial x y, map_zero] at h
  exact h.symm

omit [IsLieAbelian L] in
set_option backward.isDefEq.respectTransparency false in
private theorem lineTangent_lie (D : LieDerivation ℝ L L) (s t : ℝ) :
    ⁅lineTangent D s, lineTangent D t⁆ = 0 := by
  have hab := LieGroup.isLieAbelian_of_isMulCommutative
    (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)
  have h := homTangentMap_map_lie (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, L).prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inr : Multiplicative ℝ →* D.vectorSemidirectGroup)
    (SemidirectProduct.contMDiff_inr _ _ _) s t
  rw [hab.trivial s t, map_zero] at h
  exact h.symm

omit [IsLieAbelian L] in
private theorem mixedTangent_lie (D : LieDerivation ℝ L L) (t : ℝ) (x : L) :
    ⁅lineTangent D t, normalTangent D x⁆ = normalTangent D (t • D x) :=
  SemidirectProduct.lie_homTangentMap_inr_inl _ _ _
    (Multiplicative.contMDiff_expLinearAction _) _ _ _
    (Multiplicative.hasDerivAt_homTangentMap_expLinearAction _ t x)

/-- The explicit actual tangent Lie equivalence for the constructed group.
The normal inclusion and line inclusion are differentiated at the identity. -/
def vectorSemidirectTangentEquiv (D : LieDerivation ℝ L L) :
    (L ⋊⁅LieAlgebra.scalarDerivationAction D⁆ ℝ) ≃ₗ⁅ℝ⁆
      GroupLieAlgebra (𝓘(ℝ, L).prod 𝓘(ℝ, ℝ)) D.vectorSemidirectGroup where
  __ := (LieAlgebra.SemiDirectSum.toProdl (LieAlgebra.scalarDerivationAction D)).trans
    (SemidirectProduct.tangentProdEquiv _ _ _).symm.toLinearEquiv
  map_lie' := by
    intro x y
    let ρ := Multiplicative.expLinearAction D.toLinearMap.toContinuousLinearMap
    change (SemidirectProduct.tangentProdEquiv ρ 𝓘(ℝ, L) 𝓘(ℝ, ℝ)).symm
        ((⁅x.left, y.left⁆ : L) + x.right • D y.left - y.right • D x.left,
          (⁅x.right, y.right⁆ : ℝ)) =
      ⁅(SemidirectProduct.tangentProdEquiv ρ 𝓘(ℝ, L) 𝓘(ℝ, ℝ)).symm (x.left, x.right),
        (SemidirectProduct.tangentProdEquiv ρ 𝓘(ℝ, L) 𝓘(ℝ, ℝ)).symm (y.left, y.right)⁆
    simp only [SemidirectProduct.tangentProdEquiv_symm_apply]
    change normalTangent D (⁅x.left, y.left⁆ + x.right • D y.left - y.right • D x.left) +
        lineTangent D ⁅x.right, y.right⁆ =
      ⁅normalTangent D x.left + lineTangent D x.right,
        normalTangent D y.left + lineTangent D y.right⁆
    have hr : ⁅x.right, y.right⁆ = 0 := by
      change x.right * y.right - y.right * x.right = 0
      ring
    rw [LieModule.IsTrivial.trivial x.left y.left, hr, map_zero, zero_add, add_zero]
    simp only [map_sub, add_lie, lie_add, normalTangent_lie, lineTangent_lie,
      mixedTangent_lie, zero_add, add_zero]
    rw [← lie_skew (normalTangent D x.left) (lineTangent D y.right), mixedTangent_lie]
    abel

/-- The integration equivalence is the differential of the actual inclusions. -/
@[simp] theorem vectorSemidirectTangentEquiv_apply (D : LieDerivation ℝ L L)
    (x : L ⋊⁅LieAlgebra.scalarDerivationAction D⁆ ℝ) :
    D.vectorSemidirectTangentEquiv x =
      homTangentMap (I := 𝓘(ℝ, L)) (I' := 𝓘(ℝ, L).prod 𝓘(ℝ, ℝ))
        (SemidirectProduct.inl : Multiplicative L →* D.vectorSemidirectGroup) x.left +
      homTangentMap (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, L).prod 𝓘(ℝ, ℝ))
        (SemidirectProduct.inr : Multiplicative ℝ →* D.vectorSemidirectGroup) x.right :=
  SemidirectProduct.tangentProdEquiv_symm_apply _ _ _ (x.left, x.right)

end LieDerivation
