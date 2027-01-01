/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SemidirectProduct
import RicciFlow.Geometry.LieGroup.HomLieAlgebra
import Mathlib.Algebra.Lie.SemiDirect

/-! # Actual tangent coordinates of a smooth semidirect product

The tangent decomposition is the differential of the actual product
coordinate diffeomorphism. The canonical inclusions have the expected
differentials, and differentiating their conjugation relation identifies the
action of the second factor on the first.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup

namespace SemidirectProduct
variable {N G : Type*} [Group N] [Group G] (ρ : G →* MulAut N)
  [TopologicalSpace N] [TopologicalSpace G]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [ChartedSpace H N] [ChartedSpace H' G]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  [LieGroup I ∞ N] [LieGroup J ∞ G]

/-- Product tangent coordinates, obtained by differentiating the actual
semidirect-product coordinate diffeomorphism at the identity. -/
def tangentProdEquiv : GroupLieAlgebra (I.prod J) (N ⋊[ρ] G) ≃L[ℝ]
    GroupLieAlgebra I N × GroupLieAlgebra J G :=
  (diffeomorphProd ρ I J (n := ∞)).mfderivToContinuousLinearEquiv (by simp) 1

@[simp] theorem tangentProdEquiv_apply (v : GroupLieAlgebra (I.prod J) (N ⋊[ρ] G)) :
    tangentProdEquiv ρ I J v =
      mfderiv (I.prod J) (I.prod J) (diffeomorphProd ρ I J (n := ∞)) 1 v := rfl

/-- The first inclusion differentiates to the first-coordinate inclusion. -/
theorem tangentProdEquiv_homTangentMap_inl (v : GroupLieAlgebra I N) :
    tangentProdEquiv ρ I J (homTangentMap (I := I) (I' := I.prod J)
      (inl : N →* N ⋊[ρ] G) v) = (v, 0) := by
  have h := congrArg (fun T => T v) (mfderiv_comp (I' := I.prod J) (1 : N)
    ((diffeomorphProd ρ I J (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_inl ρ I J (n := ∞)).mdifferentiableAt (by simp)))
  have he : (diffeomorphProd ρ I J (n := ∞)) ∘ (inl : N → N ⋊[ρ] G) =
      (fun x : N => (x, (1 : G))) := rfl
  rw [he, mfderiv_prod_left] at h
  exact h.symm

/-- The second inclusion differentiates to the second-coordinate inclusion. -/
theorem tangentProdEquiv_homTangentMap_inr (v : GroupLieAlgebra J G) :
    tangentProdEquiv ρ I J (homTangentMap (I := J) (I' := I.prod J)
      (inr : G →* N ⋊[ρ] G) v) = (0, v) := by
  have h := congrArg (fun T => T v) (mfderiv_comp (I' := I.prod J) (1 : G)
    ((diffeomorphProd ρ I J (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_inr ρ I J (n := ∞)).mdifferentiableAt (by simp)))
  have he : (diffeomorphProd ρ I J (n := ∞)) ∘ (inr : G → N ⋊[ρ] G) =
      (fun x : G => ((1 : N), x)) := rfl
  rw [he, mfderiv_prod_right] at h
  exact h.symm

/-- Every actual tangent vector is the sum of the two differentiated inclusions. -/
theorem tangentProdEquiv_symm_apply (v : GroupLieAlgebra I N × GroupLieAlgebra J G) :
    (tangentProdEquiv ρ I J).symm v =
      homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) v.1 +
        homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) v.2 := by
  apply (tangentProdEquiv ρ I J).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_add,
    tangentProdEquiv_homTangentMap_inl, tangentProdEquiv_homTangentMap_inr]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

variable (hρ : ContMDiff (J.prod I) I ∞ (fun p : G × N => ρ p.1 p.2))

include hρ in
/-- The actual differentiated normal-factor inclusion intertwines the prescribed
automorphism action with conjugation by the acting factor. -/
theorem adjoint_inr_homTangentMap_inl (g : G) (v : GroupLieAlgebra I N) :
    adjointContinuous (I := I.prod J) (inr g : N ⋊[ρ] G)
      (homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) v) =
      homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G)
        (homTangentMap (I := I) (I' := I) (ρ g).toMonoidHom v) := by
  let _ := lieGroup_of_contMDiff ρ I J hρ
  have hg : ContMDiff I I ∞ (ρ g) := hρ.comp (contMDiff_const.prodMk contMDiff_id)
  have he : (MulAut.conj (inr g : N ⋊[ρ] G)).toMonoidHom.comp inl =
      (inl : N →* N ⋊[ρ] G).comp (ρ g).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_inv] using (inl_aut (φ := ρ) g x).symm
  have hd := congrArg (fun f : N →* N ⋊[ρ] G => homTangentMap (I := I) (I' := I.prod J) f v) he
  rw [homTangentMap_comp _ _ (contMDiff_inl ρ I J) (contMDiff_conj (inr g)),
    homTangentMap_comp _ _ hg (contMDiff_inl ρ I J)] at hd
  exact hd

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [T2Space N] [T2Space G] [I.Boundaryless] [J.Boundaryless]
  [LieGroup (I.prod J) ∞ (N ⋊[ρ] G)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : CompleteSpace F := FiniteDimensional.complete ℝ F
private local instance : LieGroup I (minSmoothness ℝ 3) N :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup J (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup (I.prod J) (minSmoothness ℝ 3) (N ⋊[ρ] G) :=
  LieGroup.of_le (n := ∞) (by simp)

include hρ in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed tangent bracket is the actual infinitesimal action. The hypothesis
is a derivative of the prescribed group action, not a bracket compatibility
assumption. The Lie-group instance can be supplied by `lieGroup_of_contMDiff`. -/
theorem lie_homTangentMap_inr_inl (u : GroupLieAlgebra J G)
    (v w : GroupLieAlgebra I N)
    (hd : HasDerivAt (F := E)
      (fun t => homTangentMap (I := I) (I' := I)
        (ρ (oneParameterCurve u t)).toMonoidHom v) w 0) :
    ⁅homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) u,
      homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) v⁆ =
      homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) w := by
  let T : E →L[ℝ] E × F :=
    homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G)
  have hl := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hr := hasDerivAt_adjoint_oneParameter_apply
    (homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) u)
    (homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) v)
  have he : (fun t => T (homTangentMap (I := I) (I' := I)
      (ρ (oneParameterCurve u t)).toMonoidHom v)) =
      (fun t => adjointContinuous (I := I.prod J)
        (oneParameterCurve
          (homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) u) t)
        (homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) v)) := by
    funext t
    rw [← map_oneParameterCurve (inr : G →* N ⋊[ρ] G) (contMDiff_inr ρ I J)]
    exact (adjoint_inr_homTangentMap_inl ρ I J hρ (oneParameterCurve u t) v).symm
  change HasDerivAt (F := E × F)
    (fun t => T (homTangentMap (I := I) (I' := I)
      (ρ (oneParameterCurve u t)).toMonoidHom v)) (T w) 0 at hl
  rw [he] at hl
  exact (hl.unique hr).symm

/-- The canonical tangent Lie algebra of a smooth semidirect product is the
algebraic semidirect sum for the differentiated action. Every map in the
equivalence is an actual differential of the product coordinates or inclusion.
No tangent-bracket identification is assumed. -/
def tangentSemidirectEquiv
    (hρ : ContMDiff (J.prod I) I ∞ (fun p : G × N => ρ p.1 p.2))
    (ψ : GroupLieAlgebra J G →ₗ⁅ℝ⁆
      LieDerivation ℝ (GroupLieAlgebra I N) (GroupLieAlgebra I N))
    (hψ : ∀ (u : GroupLieAlgebra J G) (v : GroupLieAlgebra I N),
      HasDerivAt (F := E) (fun t => homTangentMap (I := I) (I' := I)
        (ρ (oneParameterCurve u t)).toMonoidHom v) (ψ u v) 0) :
    (GroupLieAlgebra I N ⋊⁅ψ⁆ GroupLieAlgebra J G) ≃ₗ⁅ℝ⁆
      GroupLieAlgebra (I.prod J) (N ⋊[ρ] G) where
  __ := (LieAlgebra.SemiDirectSum.toProdl ψ).trans (tangentProdEquiv ρ I J).symm.toLinearEquiv
  map_lie' := by
    intro x y
    change (tangentProdEquiv ρ I J).symm
        (⁅x.left, y.left⁆ + ψ x.right y.left - ψ y.right x.left, ⁅x.right, y.right⁆) =
      ⁅(tangentProdEquiv ρ I J).symm (x.left, x.right),
        (tangentProdEquiv ρ I J).symm (y.left, y.right)⁆
    simp only [tangentProdEquiv_symm_apply, map_add, map_sub, add_lie, lie_add]
    rw [homTangentMap_map_lie _ (contMDiff_inl ρ I J),
      homTangentMap_map_lie _ (contMDiff_inr ρ I J),
      lie_homTangentMap_inr_inl ρ I J hρ _ _ _ (hψ x.right y.left),
      ← lie_skew
        (homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) x.left)
        (homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) y.right),
      lie_homTangentMap_inr_inl ρ I J hρ _ _ _ (hψ y.right x.left)]
    abel

/-- The semidirect tangent equivalence maps a pair to the sum of the actual
identity differentials of the two factor inclusions. -/
@[simp] theorem tangentSemidirectEquiv_apply
    (ψ : GroupLieAlgebra J G →ₗ⁅ℝ⁆
      LieDerivation ℝ (GroupLieAlgebra I N) (GroupLieAlgebra I N))
    (hψ : ∀ (u : GroupLieAlgebra J G) (v : GroupLieAlgebra I N),
      HasDerivAt (F := E) (fun t => homTangentMap (I := I) (I' := I)
        (ρ (oneParameterCurve u t)).toMonoidHom v) (ψ u v) 0)
    (x : GroupLieAlgebra I N ⋊⁅ψ⁆ GroupLieAlgebra J G) :
    tangentSemidirectEquiv ρ I J hρ ψ hψ x =
      homTangentMap (I := I) (I' := I.prod J) (inl : N →* N ⋊[ρ] G) x.left +
        homTangentMap (I := J) (I' := I.prod J) (inr : G →* N ⋊[ρ] G) x.right :=
  tangentProdEquiv_symm_apply ρ I J (x.left, x.right)

end SemidirectProduct
