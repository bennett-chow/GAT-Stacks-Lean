/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.IntegratedDerivation
import RicciFlow.Geometry.LieGroup.SemidirectCoordinates
import RicciFlow.Geometry.LieGroup.VectorCoordinates
import RicciFlow.Geometry.LieGroup.SemidirectTangent
import RicciFlow.Algebra.Lie.CodimensionOne

/-! # Extending a Lie algebra integration by a derivation

The normal algebra can be nonabelian. Its actual integration and global
ordered exponential coordinates produce the smooth action, the semidirect
Lie group, its global coordinates, and its canonical tangent Lie equivalence.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup
namespace LieGroup.OrderedExponentialCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {ι : Type*} [Fintype ι]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual group extension by the integrated derivation action. -/
abbrev semidirectGroup (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :=
  G ⋊[c.derivationAction e D] Multiplicative ℝ

instance instLieGroupSemidirect (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    LieGroup (I.prod 𝓘(ℝ, ℝ)) ∞ (c.semidirectGroup e D) :=
  SemidirectProduct.lieGroup_of_contMDiff _ _ _ (c.contMDiff_derivationAction e D)

private local instance (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    LieGroup (I.prod 𝓘(ℝ, ℝ)) (minSmoothness ℝ 3) (c.semidirectGroup e D) :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Global coordinates for the constructed extension, with the normal factors
before the real acting factor. -/
def semidirectCoordinates (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    OrderedExponentialCoordinates (I := I.prod 𝓘(ℝ, ℝ))
      (G := c.semidirectGroup e D) (ι ⊕ PUnit) :=
  SemidirectProduct.orderedCoordinates _ _ _ c Multiplicative.orderedCoordinatesReal

private def normalTangent (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    L →ₗ[ℝ] GroupLieAlgebra (I.prod 𝓘(ℝ, ℝ)) (c.semidirectGroup e D) :=
  (homTangentMap (I := I) (I' := I.prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inl : G →* c.semidirectGroup e D)).toLinearMap.comp e.toLinearMap

private def lineTangent (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    ℝ →L[ℝ] GroupLieAlgebra (I.prod 𝓘(ℝ, ℝ)) (c.semidirectGroup e D) :=
  homTangentMap (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inr : Multiplicative ℝ →* c.semidirectGroup e D)

private theorem normalTangent_lie (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) (x y : L) :
    ⁅normalTangent c e D x, normalTangent c e D y⁆ = normalTangent c e D ⁅x, y⁆ := by
  change ⁅homTangentMap _ (e x), homTangentMap _ (e y)⁆ = homTangentMap _ (e ⁅x, y⁆)
  rw [e.map_lie, homTangentMap_map_lie _ (SemidirectProduct.contMDiff_inl _ _ _)]

set_option backward.isDefEq.respectTransparency false in
private theorem lineTangent_lie (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) (s t : ℝ) :
    ⁅lineTangent c e D s, lineTangent c e D t⁆ = 0 := by
  have hab := LieGroup.isLieAbelian_of_isMulCommutative
    (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)
  have h := homTangentMap_map_lie (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inr : Multiplicative ℝ →* c.semidirectGroup e D)
    (SemidirectProduct.contMDiff_inr _ _ _) s t
  rw [hab.trivial s t, map_zero] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem mixedTangent_lie (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) (t : ℝ) (x : L) :
    ⁅lineTangent c e D t, normalTangent c e D x⁆ = normalTangent c e D (t • D x) := by
  have h := SemidirectProduct.lie_homTangentMap_inr_inl _ _ _
    (c.contMDiff_derivationAction e D) t (e x) _
    (c.hasDerivAt_homTangentMap_derivationAction e D t (e x))
  have he : (e (t • D x) : E) = t • (e (D (e.symm (e x))) : E) := by
    simpa only [e.symm_apply_apply] using! e.map_smul t (D x)
  exact h.trans (congrArg (homTangentMap (I := I) (I' := I.prod 𝓘(ℝ, ℝ))
    (SemidirectProduct.inl : G →* c.semidirectGroup e D)) he.symm)

/-- The canonical tangent Lie algebra of the constructed group is exactly the
prescribed algebraic semidirect extension, including its nonabelian normal bracket. -/
def semidirectTangentEquiv (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L) :
    (L ⋊⁅LieAlgebra.scalarDerivationAction D⁆ ℝ) ≃ₗ⁅ℝ⁆
      GroupLieAlgebra (I.prod 𝓘(ℝ, ℝ)) (c.semidirectGroup e D) where
  __ := ((LieAlgebra.SemiDirectSum.toProdl (LieAlgebra.scalarDerivationAction D)).trans
    (e.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ))).trans
    (SemidirectProduct.tangentProdEquiv _ _ _).symm.toLinearEquiv
  map_lie' := by
    intro x y
    let ρ := c.derivationAction e D
    change (SemidirectProduct.tangentProdEquiv ρ I 𝓘(ℝ, ℝ)).symm
        (e (⁅x.left, y.left⁆ + x.right • D y.left - y.right • D x.left),
          (⁅x.right, y.right⁆ : ℝ)) =
      ⁅(SemidirectProduct.tangentProdEquiv ρ I 𝓘(ℝ, ℝ)).symm (e x.left, x.right),
        (SemidirectProduct.tangentProdEquiv ρ I 𝓘(ℝ, ℝ)).symm (e y.left, y.right)⁆
    simp only [SemidirectProduct.tangentProdEquiv_symm_apply]
    change normalTangent c e D (⁅x.left, y.left⁆ + x.right • D y.left - y.right • D x.left) +
        lineTangent c e D ⁅x.right, y.right⁆ =
      ⁅normalTangent c e D x.left + lineTangent c e D x.right,
        normalTangent c e D y.left + lineTangent c e D y.right⁆
    have hr : ⁅x.right, y.right⁆ = 0 := by
      change x.right * y.right - y.right * x.right = 0
      ring
    simp only [hr, map_zero, add_zero, map_add, map_sub, add_lie, lie_add,
      normalTangent_lie, lineTangent_lie, mixedTangent_lie]
    rw [← lie_skew (normalTangent c e D x.left) (lineTangent c e D y.right),
      mixedTangent_lie]
    abel

/-- The equivalence is the sum of the actual inclusion differentials. -/
@[simp] theorem semidirectTangentEquiv_apply
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) (D : LieDerivation ℝ L L)
    (x : L ⋊⁅LieAlgebra.scalarDerivationAction D⁆ ℝ) :
    c.semidirectTangentEquiv e D x =
      homTangentMap (I := I) (I' := I.prod 𝓘(ℝ, ℝ))
        (SemidirectProduct.inl : G →* c.semidirectGroup e D) (e x.left) +
      homTangentMap (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
        (SemidirectProduct.inr : Multiplicative ℝ →* c.semidirectGroup e D) x.right :=
  SemidirectProduct.tangentProdEquiv_symm_apply _ _ _ (e x.left, x.right)

end LieGroup.OrderedExponentialCoordinates
