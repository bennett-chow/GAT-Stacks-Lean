/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ProductDifferential
import RicciFlow.Geometry.LieGroup.LieHomAdjoint
import RicciFlow.Geometry.LieGroup.ExponentialSmooth

/-! # Ordered exponential coordinates and Lie homomorphisms

Finite ordered products of actual one-parameter subgroups have derivatives
which intertwine any homomorphism of the tangent Lie algebras. The proof uses
the actual product differential, with `Ad(tail⁻¹)` on each preceding column,
and the actual adjoint-exponential identity. No integrating group map is input.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {ι : Type*}

/-- Ordered products of actual one-parameter subgroups. The list fixes the order. -/
def orderedExponential (v : ι → GroupLieAlgebra I G) (l : List ι) (t : ι → ℝ) : G :=
  (l.map (fun i => oneParameterCurve (v i) (t i))).prod

omit [FiniteDimensional ℝ E] in
@[simp] theorem orderedExponential_nil (v : ι → GroupLieAlgebra I G) (t : ι → ℝ) :
    orderedExponential v [] t = 1 := rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem orderedExponential_cons (v : ι → GroupLieAlgebra I G)
    (i : ι) (l : List ι) (t : ι → ℝ) :
    orderedExponential v (i :: l) t =
      oneParameterCurve (v i) (t i) * orderedExponential v l t := rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem orderedExponential_zero (v : ι → GroupLieAlgebra I G) (l : List ι) :
    orderedExponential v l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [orderedExponential_cons, Pi.zero_apply, oneParameterCurve_zero, ih, one_mul]

variable [Fintype ι]

/-- The ordered exponential map is smooth in its real coordinates. -/
theorem contMDiff_orderedExponential (v : ι → GroupLieAlgebra I G) (l : List ι) :
    ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ (orderedExponential v l) := by
  induction l with
  | nil => exact contMDiff_const
  | cons i l ih =>
    exact ((contMDiff_oneParameterCurve (v i)).comp
      (contDiff_apply ℝ ℝ i).contMDiff).mul ih

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- A single exponential column has constant left-trivialized differential. -/
theorem leftTrivializedDifferential_oneParameter_comp (v : GroupLieAlgebra I G)
    (ℓ : P →L[ℝ] ℝ) (x u : P) :
    leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P))
      (fun y => oneParameterCurve v (ℓ y)) x u = ℓ u • v := by
  apply (leftTranslateTangentEquiv (I := I) (oneParameterCurve v (ℓ x))).injective
  change mulInvariantVectorField
    (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P))
      (fun y => oneParameterCurve v (ℓ y)) x u) (oneParameterCurve v (ℓ x)) = _
  rw [leftTranslate_leftTrivializedDifferential]
  have hd := (isMIntegralCurve_oneParameterCurve v (ℓ x)).comp x
    (ℓ.hasFDerivAt.hasMFDerivAt)
  have he := congrArg (fun T => T u) hd.mfderiv
  change mfderiv 𝓘(ℝ, P) I (fun y => oneParameterCurve v (ℓ y)) x u =
    ℓ u • mulInvariantVectorField v (oneParameterCurve v (ℓ x)) at he
  simpa only [leftTranslateTangentEquiv_apply, mulInvariantVectorField, map_smul] using! he

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' ∞ G'] [T2Space G'] [I'.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup I' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by simp)

omit [Fintype ι] in
/-- A tangent Lie map intertwines the adjoints of corresponding ordered products. -/
theorem lieHom_adjoint_orderedExponential
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G')
    (v : ι → GroupLieAlgebra I G) (l : List ι) (t : ι → ℝ)
    (w : GroupLieAlgebra I G) :
    F (adjointContinuous (I := I) (orderedExponential v l t) w) =
      adjointContinuous (I := I') (orderedExponential (F ∘ v) l t) (F w) := by
  induction l with
  | nil => simp only [orderedExponential_nil, adjointContinuous_one, ContinuousLinearMap.id_apply]
  | cons i l ih =>
    simp only [orderedExponential_cons, adjointContinuous_mul, ContinuousLinearMap.comp_apply]
    rw [lieHom_adjoint_oneParameter, ih]
    rfl

omit [Fintype ι] in
/-- The inverse-tail adjoint intertwining required by the product derivative. -/
theorem lieHom_adjoint_orderedExponential_inv
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G')
    (v : ι → GroupLieAlgebra I G) (l : List ι) (t : ι → ℝ)
    (w : GroupLieAlgebra I G) :
    F (adjointContinuous (I := I) (orderedExponential v l t)⁻¹ w) =
      adjointContinuous (I := I') (orderedExponential (F ∘ v) l t)⁻¹ (F w) := by
  have h := lieHom_adjoint_orderedExponential F v l t
    (adjointContinuous (I := I) (orderedExponential v l t)⁻¹ w)
  rw [← ContinuousLinearMap.comp_apply, ← adjointContinuous_mul, mul_inv_cancel,
    adjointContinuous_one, ContinuousLinearMap.id_apply] at h
  have h' := congrArg (adjointContinuous (I := I') (orderedExponential (F ∘ v) l t)⁻¹) h
  rw [← ContinuousLinearMap.comp_apply, ← adjointContinuous_mul, inv_mul_cancel,
    adjointContinuous_one, ContinuousLinearMap.id_apply] at h'
  exact h'.symm

set_option backward.isDefEq.respectTransparency false in
/-- Every column of the actual ordered-product differential intertwines a Lie
homomorphism, after left trivialization in its source and target groups. -/
theorem lieHom_leftTrivializedDifferential_orderedExponential
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G')
    (v : ι → GroupLieAlgebra I G) (l : List ι) (t u : ι → ℝ) :
    F (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ι → ℝ))
      (orderedExponential v l) t u) =
    leftTrivializedDifferential (I := I') (J := 𝓘(ℝ, ι → ℝ))
      (orderedExponential (F ∘ v) l) t u := by
  induction l with
  | nil =>
    change F (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ι → ℝ))
      (fun _ : ι → ℝ => (1 : G)) t u) =
      leftTrivializedDifferential (I := I') (J := 𝓘(ℝ, ι → ℝ))
        (fun _ : ι → ℝ => (1 : G')) t u
    simp only [leftTrivializedDifferential, mfderiv_const,
      ContinuousLinearMap.comp_apply]
    change F ((leftTranslateTangentEquiv (I := I) (1 : G)).symm 0) =
      (leftTranslateTangentEquiv (I := I') (1 : G')).symm 0
    simp only [map_zero]
  | cons i l ih =>
    have hs := ((contMDiff_oneParameterCurve (v i)).comp
      (contDiff_apply ℝ ℝ i).contMDiff).mdifferentiableAt (x := t) (by simp)
    have hs' := ((contMDiff_oneParameterCurve (F (v i))).comp
      (contDiff_apply ℝ ℝ i).contMDiff).mdifferentiableAt (x := t) (by simp)
    have ht := (contMDiff_orderedExponential v l).mdifferentiableAt (x := t) (by simp)
    have ht' := (contMDiff_orderedExponential (F ∘ v) l).mdifferentiableAt (x := t) (by simp)
    change F (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ι → ℝ))
      (fun y => oneParameterCurve (v i) (y i) * orderedExponential v l y) t u) =
      leftTrivializedDifferential (I := I') (J := 𝓘(ℝ, ι → ℝ))
        (fun y => oneParameterCurve (F (v i)) (y i) * orderedExponential (F ∘ v) l y) t u
    erw [leftTrivializedDifferential_mul hs ht, leftTrivializedDifferential_mul hs' ht']
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add,
      lieHom_adjoint_orderedExponential_inv, ih]
    erw [leftTrivializedDifferential_oneParameter_comp (v i)
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) t u,
      leftTrivializedDifferential_oneParameter_comp (F (v i))
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) t u]
    rw [map_smul]

end LieGroup
