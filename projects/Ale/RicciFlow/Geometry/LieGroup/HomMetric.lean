/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantMetric

/-! # Smooth group homomorphisms and left-invariant metrics

The differential of an actual smooth homomorphism intertwines invariant fields.
An inner-product-preserving differential at the identity therefore preserves the
constructed metrics everywhere. Neither surjectivity nor injectivity is assumed.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

/-- The identity differential, with its target explicitly the tangent space at
the target identity. A homomorphism sends identity to identity. -/
def homTangentMap (f : G →* G') : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I' G' :=
  mfderiv I I' f 1

omit [LieGroup I ∞ G] [LieGroup I' ∞ G'] in
theorem homTangentMap_apply (f : G →* G') (v : GroupLieAlgebra I G) :
    homTangentMap (I := I) (I' := I') f v = mfderiv I I' f 1 v := rfl

omit [LieGroup I ∞ G] in
/-- The identity homomorphism has identity tangent map. -/
@[simp] theorem homTangentMap_id :
    homTangentMap (I := I) (I' := I) (MonoidHom.id G) =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra I G) := by
  exact mfderiv_id

section Composition
variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G'']

omit [LieGroup I ∞ G] [LieGroup I' ∞ G'] in
/-- Identity differentials of smooth homomorphisms respect composition. -/
theorem homTangentMap_comp (f : G →* G') (h : G' →* G'')
    (hf : ContMDiff I I' ∞ f) (hh : ContMDiff I' I'' ∞ h) :
    homTangentMap (I := I) (I' := I'') (h.comp f) =
      (homTangentMap (I := I') (I' := I'') h).comp
        (homTangentMap (I := I) (I' := I') f) := by
  have he := mfderiv_comp (I' := I') 1
    (hh.mdifferentiableAt (x := f 1) (by simp)) (hf.mdifferentiableAt (x := 1) (by simp))
  rw [map_one] at he
  exact he
end Composition

/-- The actual differential of a smooth homomorphism intertwines left-invariant fields. -/
theorem mfderiv_hom_mulInvariantVectorField (f : G →* G')
    (hf : ContMDiff I I' ∞ f) (g : G) (v : GroupLieAlgebra I G) :
    mfderiv I I' f g (mulInvariantVectorField v g) =
      mulInvariantVectorField (homTangentMap (I := I) (I' := I') f v) (f g) := by
  have hL : MDifferentiableAt I I (fun h : G => g * h) 1 :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have hL' : MDifferentiableAt I' I' (fun h : G' => f g * h) (f 1) :=
    (contMDiff_mul_left (I := I') (n := ∞)).mdifferentiableAt (by simp)
  have hA := congrArg (fun T => T v)
    (mfderiv_comp (I' := I) 1 (hf.mdifferentiableAt (x := g * 1) (by simp)) hL)
  have hB := congrArg (fun T => T v)
    (mfderiv_comp (I' := I') 1 hL' (hf.mdifferentiableAt (x := 1) (by simp)))
  have heq : (f ∘ fun h : G => g * h) = (fun h : G' => f g * h) ∘ f :=
    funext fun h => f.map_mul g h
  rw [heq] at hA
  rw [mul_one] at hA
  rw [map_one] at hB
  exact hA.symm.trans hB

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- A smooth homomorphism whose differential preserves the prescribed inner
products at the identity preserves the left-invariant metrics at every point. -/
theorem leftInvariantMetric_inner_mfderiv_hom
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (d : InnerProductSpace.Core ℝ (GroupLieAlgebra I' G'))
    (f : G →* G') (hf : ContMDiff I I' ∞ f)
    (hinner : ∀ v w : GroupLieAlgebra I G,
      d.inner (homTangentMap (I := I) (I' := I') f v)
        (homTangentMap (I := I) (I' := I') f w) = c.inner v w)
    (g : G) (v w : TangentSpace I g) :
    (leftInvariantMetric d).inner (f g) (mfderiv I I' f g v) (mfderiv I I' f g w) =
      (leftInvariantMetric c).inner g v w := by
  obtain ⟨v₀, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective v
  obtain ⟨w₀, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective w
  simp only [leftTranslateTangentEquiv_apply, mfderiv_hom_mulInvariantVectorField f hf,
    leftInvariantMetric_inner_mulInvariantVectorField, hinner]

/-- Composition with any left translation preserves the metric conclusion.
This is the differential identity needed for affine quotient actions. -/
theorem leftInvariantMetric_inner_mfderiv_affine
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (d : InnerProductSpace.Core ℝ (GroupLieAlgebra I' G'))
    (f : G →* G') (hf : ContMDiff I I' ∞ f)
    (hinner : ∀ v w : GroupLieAlgebra I G,
      d.inner (homTangentMap (I := I) (I' := I') f v)
        (homTangentMap (I := I) (I' := I') f w) = c.inner v w)
    (a : G') (g : G) (v w : TangentSpace I g) :
    (leftInvariantMetric d).inner (a * f g)
      (mfderiv I I' (fun h : G => a * f h) g v)
      (mfderiv I I' (fun h : G => a * f h) g w) =
      (leftInvariantMetric c).inner g v w := by
  have hd : mfderiv I I' (fun h : G => a * f h) g =
      (mfderiv I' I' (fun h : G' => a * h) (f g)).comp (mfderiv I I' f g) :=
    mfderiv_comp (I' := I') g
      ((contMDiff_mul_left (I := I') (n := ∞)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, leftInvariantMetric_inner_mfderiv_mul_left]
  exact leftInvariantMetric_inner_mfderiv_hom c d f hf hinner g v w

end LieGroup
