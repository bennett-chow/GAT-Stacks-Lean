/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantTangent
import RicciFlow.Geometry.LieGroup.InvariantMetric
import RicciFlow.Geometry.LieGroup.HomMetric
import RicciFlow.Geometry.Hodge.FrameOneForm
import RicciFlow.Algebra.Lie.FilteredNorm
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # The actual left Maurer–Cartan form

The form is the inverse differential of left translation. Its scalar components
are genuine smooth differential forms, and their ordinary exterior derivative
is minus the corresponding component of the canonical tangent bracket.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The left Maurer–Cartan form is the actual inverse left-translation differential. -/
def maurerCartan (g : G) : TangentSpace I g ≃L[ℝ] GroupLieAlgebra I G :=
  (leftTranslateTangentEquiv g).symm

omit [FiniteDimensional ℝ E] in
@[simp] theorem maurerCartan_mulInvariantVectorField (g : G) (v : GroupLieAlgebra I G) :
    maurerCartan (I := I) g (mulInvariantVectorField v g) = v :=
  (leftTranslateTangentEquiv g).symm_apply_apply v

omit [FiniteDimensional ℝ E] in
/-- Actual left translations preserve the actual Maurer–Cartan form. -/
theorem maurerCartan_mfderiv_mul_left (a g : G) (v : TangentSpace I g) :
    maurerCartan (I := I) (a * g) (mfderiv I I (fun h : G => a * h) g v) =
      maurerCartan g v := by
  obtain ⟨v, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective v
  rw [leftTranslateTangentEquiv_apply, mfderiv_mul_left_mulInvariantVectorField,
    maurerCartan_mulInvariantVectorField, maurerCartan_mulInvariantVectorField]

section Hom
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

omit [FiniteDimensional ℝ E] in
/-- A smooth homomorphism pulls back the target Maurer–Cartan form through its
actual identity differential. -/
theorem maurerCartan_mfderiv_hom (f : G →* G') (hf : ContMDiff I I' ∞ f)
    (g : G) (v : TangentSpace I g) :
    maurerCartan (I := I') (f g) (mfderiv I I' f g v) =
      homTangentMap (I := I) (I' := I') f (maurerCartan g v) := by
  obtain ⟨v, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective v
  rw [leftTranslateTangentEquiv_apply, mfderiv_hom_mulInvariantVectorField f hf,
    maurerCartan_mulInvariantVectorField, maurerCartan_mulInvariantVectorField]

end Hom

private theorem contMDiff_maurerCartanComponent (ℓ : E →L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun g : G => (⟨g, ℓ.comp (maurerCartan g).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun g : G => TangentSpace I g →L[ℝ] ℝ))) := by
  intro g₀
  have h := contMDiff_leftTranslateTangentEquiv_symm (I := I) (G := G) g₀
  rw [contMDiffAt_hom_bundle] at h ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  let B : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.compL ℝ E E ℝ ℓ
  have hc := B.contDiff.contMDiff.contMDiffAt.comp g₀ h.2
  convert hc using 1
  funext g
  ext v
  simp only [B, maurerCartan, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

/-- A scalar component of the actual Maurer–Cartan form, bundled as a smooth one-form. -/
def maurerCartanComponent (ℓ : E →L[ℝ] ℝ) : DifferentialForm I G 1 :=
  DifferentialForm.ofCotangent (fun g => ℓ.comp (maurerCartan g).toContinuousLinearMap)
    (contMDiff_maurerCartanComponent ℓ)

@[simp] theorem maurerCartanComponent_apply (ℓ : E →L[ℝ] ℝ)
    (g : G) (v : Fin 1 → TangentSpace I g) :
    maurerCartanComponent (I := I) ℓ g v = ℓ (maurerCartan g (v 0)) := rfl

variable [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary exterior derivative of a scalar Maurer–Cartan component is minus
that component of the actual canonical bracket, evaluated on invariant fields. -/
theorem exteriorDerivative_maurerCartanComponent_invariant (ℓ : E →L[ℝ] ℝ)
    (g : G) (v w : GroupLieAlgebra I G) :
    DifferentialForm.exteriorDerivative (maurerCartanComponent (I := I) ℓ) g
      ![mulInvariantVectorField v g, mulInvariantVectorField w g] =
        -ℓ (⁅v, w⁆ : GroupLieAlgebra I G) := by
  let c := (Module.finBasis ℝ (GroupLieAlgebra I G)).euclideanInnerProductCore
  let metric := leftInvariantMetric c
  let X : Fin 2 → Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯ :=
    ![⟨mulInvariantVectorField v, contMDiff_mulInvariantVectorField_smooth v⟩,
      ⟨mulInvariantVectorField w, contMDiff_mulInvariantVectorField_smooth w⟩]
  have h := Geometry.Hodge.Frame.exteriorDerivative_one_apply_frame metric X
    (maurerCartanComponent ℓ) 0 1 g
  have hc (i : Fin 2) : Geometry.Hodge.Frame.oneFormCoefficient metric X
      (maurerCartanComponent ℓ) i =
        ContMDiffMap.const (I := I) (M := G) (if i = 0 then ℓ v else ℓ w) := by
    ext h
    fin_cases i <;> simp [Geometry.Hodge.Frame.oneFormCoefficient_apply, X, ContMDiffMap.const]
  have hd (Y : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯) (a : ℝ) :
      Geometry.Hodge.Frame.directionalDerivative Y
        (ContMDiffMap.const (I := I) (M := G) a) g = 0 := by
    change mfderiv I 𝓘(ℝ, ℝ) (fun _ : G => a) g (Y g) = 0
    rw [mfderiv_const]
    rfl
  simp only [hc, hd, sub_self, zero_sub] at h
  change DifferentialForm.exteriorDerivative (maurerCartanComponent ℓ) g
      ![mulInvariantVectorField v g, mulInvariantVectorField w g] =
    -ℓ (maurerCartan g (VectorField.mlieBracket I
      (mulInvariantVectorField v) (mulInvariantVectorField w) g)) at h
  rw [← mulInvariantVector_mlieBracket, maurerCartan_mulInvariantVectorField] at h
  exact h

/-- The actual Maurer–Cartan equation on arbitrary tangent vectors. -/
theorem exteriorDerivative_maurerCartanComponent (ℓ : E →L[ℝ] ℝ)
    (g : G) (v w : TangentSpace I g) :
    DifferentialForm.exteriorDerivative (maurerCartanComponent (I := I) ℓ) g ![v, w] =
      -ℓ (⁅maurerCartan g v, maurerCartan g w⁆ : GroupLieAlgebra I G) := by
  obtain ⟨v, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective v
  obtain ⟨w, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective w
  simpa only [leftTranslateTangentEquiv_apply, maurerCartan_mulInvariantVectorField] using
    exteriorDerivative_maurerCartanComponent_invariant ℓ g v w

section Pullback
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [J.Boundaryless]

/-- Every smooth map pulls back the actual Maurer–Cartan equation. The derivative
is the ordinary exterior derivative of genuine pulled-back smooth forms. -/
theorem exteriorDerivative_pullback_maurerCartanComponent
    (f : M → G) (hf : ContMDiff J I ∞ f) (ℓ : E →L[ℝ] ℝ)
    (x : M) (v w : TangentSpace J x) :
    DifferentialForm.exteriorDerivative
        (DifferentialForm.pullback f hf (maurerCartanComponent ℓ)) x ![v, w] =
      -ℓ (⁅maurerCartan (f x) (mfderiv J I f x v),
        maurerCartan (f x) (mfderiv J I f x w)⁆ : GroupLieAlgebra I G) := by
  rw [← DifferentialForm.exteriorDerivative_pullback]
  change DifferentialForm.exteriorDerivative (maurerCartanComponent ℓ) (f x)
    (fun i => mfderiv J I f x (![v, w] i)) = _
  have he : (fun i => mfderiv J I f x (![v, w] i)) =
      ![mfderiv J I f x v, mfderiv J I f x w] := by
    ext i
    fin_cases i <;> rfl
  rw [he, exteriorDerivative_maurerCartanComponent]

end Pullback

end LieGroup
