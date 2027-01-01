/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointDerivative
import RicciFlow.Geometry.LieGroup.OneParameterHom

/-! # Differentiating arbitrary smooth group homomorphisms

The actual differential of a smooth homomorphism intertwines conjugation.
Differentiating this identity along the constructed one-parameter curves proves
preservation of the canonical tangent Lie bracket. No injectivity or inverse
of the homomorphism is required.
-/

noncomputable section
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

/-- The identity differential of a smooth homomorphism intertwines the actual
adjoint actions of source and target. -/
theorem homTangentMap_comp_adjoint (f : G →* G') (hf : ContMDiff I I' ∞ f) (g : G) :
    (homTangentMap (I := I) (I' := I') f).comp (adjointContinuous (I := I) g) =
      (adjointContinuous (I := I') (f g)).comp (homTangentMap (I := I) (I' := I') f) := by
  have he : f.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (f g)).toMonoidHom.comp f := by
    ext h
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_mul, map_inv]
  have hd := congrArg (homTangentMap (I := I) (I' := I')) he
  rw [homTangentMap_comp _ _ (contMDiff_conj g) hf,
    homTangentMap_comp _ _ hf (contMDiff_conj (f g))] at hd
  exact hd

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [T2Space G] [T2Space G'] [I.Boundaryless] [I'.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : CompleteSpace E' := FiniteDimensional.complete ℝ E'
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup I' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Every smooth group homomorphism differentiates to a homomorphism of the
actual tangent Lie algebras, without an injectivity or invertibility assumption. -/
theorem homTangentMap_map_lie (f : G →* G') (hf : ContMDiff I I' ∞ f)
    (v w : GroupLieAlgebra I G) :
    homTangentMap (I := I) (I' := I') f ⁅v, w⁆ =
      ⁅homTangentMap (I := I) (I' := I') f v, homTangentMap (I := I) (I' := I') f w⁆ := by
  let F : E →L[ℝ] E' := homTangentMap (I := I) (I' := I') f
  have hl := F.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_adjoint_oneParameter_apply v w)
  have hr := hasDerivAt_adjoint_oneParameter_apply
    (homTangentMap (I := I) (I' := I') f v) (homTangentMap (I := I) (I' := I') f w)
  have he : (fun t => F (adjointContinuous (I := I) (oneParameterCurve v t) w)) =
      (fun t => adjointContinuous (I := I') (oneParameterCurve
        (homTangentMap (I := I) (I' := I') f v) t)
        (homTangentMap (I := I) (I' := I') f w)) := by
    funext t
    rw [← map_oneParameterCurve f hf]
    exact congrArg (fun T => T w) (homTangentMap_comp_adjoint f hf (oneParameterCurve v t))
  change HasDerivAt (F := E') (fun t => F (adjointContinuous (I := I) (oneParameterCurve v t) w))
    (F (show E from (⁅v, w⁆ : GroupLieAlgebra I G))) 0 at hl
  rw [he] at hl
  exact hl.unique hr

/-- The actual identity differential, bundled as a Lie algebra homomorphism. -/
def homTangentLieHom (f : G →* G') (hf : ContMDiff I I' ∞ f) :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G' where
  __ := (homTangentMap (I := I) (I' := I') f).toLinearMap
  map_lie' := homTangentMap_map_lie f hf _ _

@[simp] theorem homTangentLieHom_apply (f : G →* G') (hf : ContMDiff I I' ∞ f)
    (v : GroupLieAlgebra I G) :
    homTangentLieHom f hf v = mfderiv I I' f 1 v := rfl

/-- A smooth group isomorphism with smooth inverse differentiates to an actual
Lie algebra equivalence, including when the source and target models differ. -/
def homTangentLieEquiv (e : G ≃* G') (he : ContMDiff I I' ∞ e)
    (hi : ContMDiff I' I ∞ e.symm) : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I' G' where
  __ := homTangentLieHom e.toMonoidHom he
  invFun := homTangentMap (I := I') (I' := I) e.symm.toMonoidHom
  left_inv v := by
    have hc := congrArg (fun T => T v)
      (homTangentMap_comp e.toMonoidHom e.symm.toMonoidHom he hi)
    have hh : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
      ext g
      exact e.symm_apply_apply g
    rw [hh, homTangentMap_id] at hc
    exact hc.symm
  right_inv v := by
    have hc := congrArg (fun T => T v)
      (homTangentMap_comp e.symm.toMonoidHom e.toMonoidHom hi he)
    have hh : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G' := by
      ext g
      exact e.apply_symm_apply g
    rw [hh, homTangentMap_id] at hc
    exact hc.symm

@[simp] theorem homTangentLieEquiv_apply (e : G ≃* G') (he : ContMDiff I I' ∞ e)
    (hi : ContMDiff I' I ∞ e.symm) (v : GroupLieAlgebra I G) :
    homTangentLieEquiv e he hi v = mfderiv I I' e 1 v := rfl

end LieGroup
