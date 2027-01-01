/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointAction

/-! # Differentials of products in left-trivialized coordinates

Right translation sends a left-invariant vector to the vector transformed by
`Ad(h⁻¹)`. Thus the left-trivialized derivative of `f * g` is
`Ad(g⁻¹) df + dg`. The inverse and order are explicit: this is the tail-inverse
factor needed in differentials of ordered exponential coordinates.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- Right translation of an invariant vector introduces the inverse adjoint. -/
theorem mfderiv_mul_right_mulInvariantVectorField (g h : G) (v : GroupLieAlgebra I G) :
    mfderiv I I (fun a : G => a * h) g (mulInvariantVectorField v g) =
      mulInvariantVectorField (adjointContinuous (I := I) h⁻¹ v) (g * h) := by
  have hr := mfderiv_mul_right_adjoint h (adjointContinuous (I := I) h⁻¹ v)
  have hinv : adjointContinuous (I := I) h (adjointContinuous (I := I) h⁻¹ v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← adjointContinuous_mul, mul_inv_cancel,
      adjointContinuous_one]
    rfl
  rw [hinv] at hr
  have hA := congrArg (fun T => T v) (mfderiv_comp (I' := I) 1
    ((contMDiff_mul_right (I := I) (n := ∞) (a := h)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiableAt (by simp)))
  have hB := congrArg (fun T => T v) (mfderiv_comp (I' := I) 1
    ((contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiableAt (by simp))
    ((contMDiff_mul_right (I := I) (n := ∞) (a := h)).mdifferentiableAt (by simp)))
  have he : ((fun a : G => a * h) ∘ (fun a : G => g * a)) =
      ((fun a : G => g * a) ∘ (fun a : G => a * h)) :=
    funext fun a => mul_assoc g a h
  rw [he] at hA
  erw [mul_one] at hA
  erw [one_mul] at hB
  change _ = mfderiv I I (fun a : G => a * h) g
    (mulInvariantVectorField v g) at hA
  rw [← hA, hB]
  change mfderiv I I (fun a : G => g * a) h
    (mfderiv I I (fun a : G => a * h) 1 v) = _
  rw [hr]
  exact mfderiv_mul_left_mulInvariantVectorField g h _

set_option backward.isDefEq.respectTransparency false in
/-- Differential of group multiplication on two left-invariant vectors. -/
theorem mfderiv_mul_leftTrivialized (g h : G) (v w : GroupLieAlgebra I G) :
    mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (g, h)
        (mulInvariantVectorField v g, mulInvariantVectorField w h) =
      mulInvariantVectorField (adjointContinuous (I := I) h⁻¹ v + w) (g * h) := by
  rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
  change mfderiv I I (fun a : G => a * h) g (mulInvariantVectorField v g) +
    mfderiv I I (fun a : G => g * a) h (mulInvariantVectorField w h) = _
  rw [mfderiv_mul_right_mulInvariantVectorField, mfderiv_mul_left_mulInvariantVectorField]
  exact ((leftTranslateTangentEquiv (I := I) (g * h)).map_add _ _).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- The actual differential with its group-valued target trivialized by left translation. -/
def leftTrivializedDifferential (f : M → G) (x : M) :
    TangentSpace J x →L[ℝ] GroupLieAlgebra I G :=
  (leftTranslateTangentEquiv (I := I) (f x)).symm.toContinuousLinearMap.comp
    (mfderiv J I f x)

/-- Recover the actual differential from its left trivialization. -/
@[simp] theorem leftTranslate_leftTrivializedDifferential (f : M → G) (x : M)
    (v : TangentSpace J x) :
    mulInvariantVectorField (leftTrivializedDifferential (I := I) (J := J) f x v) (f x) =
      mfderiv J I f x v :=
  (leftTranslateTangentEquiv (I := I) (f x)).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- Product rule in the actual invariant frame, with the tail inverse adjoint. -/
theorem leftTrivializedDifferential_mul {f g : M → G} {x : M}
    (hf : MDifferentiableAt J I f x) (hg : MDifferentiableAt J I g x) :
    leftTrivializedDifferential (I := I) (J := J) (fun y => f y * g y) x =
      (adjointContinuous (I := I) (g x)⁻¹).comp
        (leftTrivializedDifferential (I := I) (J := J) f x) +
      leftTrivializedDifferential (I := I) (J := J) g x := by
  ext v
  apply (leftTranslateTangentEquiv (I := I) (f x * g x)).injective
  change mulInvariantVectorField
    (leftTrivializedDifferential (I := I) (J := J) (fun y => f y * g y) x v) (f x * g x) = _
  rw [leftTranslate_leftTrivializedDifferential]
  have hm := (contMDiff_mul I ∞).mdifferentiableAt (x := (f x, g x)) (by simp)
  have hc := mfderiv_comp (I' := I.prod I) x hm (hf.prodMk hg)
  erw [hc]
  simp only [ContinuousLinearMap.comp_apply, mfderiv_prodMk hf hg,
    add_apply]
  change mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (f x, g x)
    (mfderiv J I f x v, mfderiv J I g x v) = _
  rw [← leftTranslate_leftTrivializedDifferential f x v,
    ← leftTranslate_leftTrivializedDifferential g x v]
  exact mfderiv_mul_leftTrivialized (f x) (g x) _ _

end LieGroup
