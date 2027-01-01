import Continuation.SignatureCurvaturePotential.OperatorInner
import Continuation.SignatureCurvaturePotential.InnerRegularity
import Continuation.SignatureCurvaturePotential.FreezeField
import Continuation.SignatureAlternatingSections.Sections
import Continuation.SignatureAlternatingSections.HomSections

/-! Smoothness of the original curvature endomorphism field on actual two-forms. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection.Realization
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact TangentBundle.contMDiffVectorBundle

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

noncomputable def curvatureOperatorEndomorphismField
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    ∀ x : M, (TangentSpace I x [⋀^Fin 2]→L[Real] Real) →L[Real]
      TangentSpace I x [⋀^Fin 2]→L[Real] Real :=
  fun x => curvatureOperatorEndomorphismAt (I := I) g x ⟨A x, hA x⟩

@[simp] theorem curvatureOperatorEndomorphismField_apply
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (x : M) :
    curvatureOperatorEndomorphismField (I := I) g A hA x =
      curvatureOperatorEndomorphismAt (I := I) g x ⟨A x, hA x⟩ :=
  rfl

variable [T2Space M]

theorem curvatureOperatorEndomorphismField_contMDiff
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    ContMDiff I
      (I.prod 𝓘(Real,
        (E [⋀^Fin 2]→L[Real] Real) →L[Real] E [⋀^Fin 2]→L[Real] Real)) ∞
      (fun x => TotalSpace.mk'
        ((E [⋀^Fin 2]→L[Real] Real) →L[Real] E [⋀^Fin 2]→L[Real] Real)
        (E := fun y : M =>
          (TangentSpace I y [⋀^Fin 2]→L[Real] Real) →L[Real]
            TangentSpace I y [⋀^Fin 2]→L[Real] Real)
        x (curvatureOperatorEndomorphismField (I := I) g A hA x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E [⋀^Fin 2]→L[Real] Real)
    (V₁ := fun y : M => TangentSpace I y [⋀^Fin 2]→L[Real] Real)
    (F₂ := E [⋀^Fin 2]→L[Real] Real)
    (V₂ := fun y : M => TangentSpace I y [⋀^Fin 2]→L[Real] Real)
    (φ := curvatureOperatorEndomorphismField (I := I) g A hA)
  intro a
  have hmulti : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel 2 ℝ E) (E := fun x => Tensor0SSpace 2 I x) x
        ((curvatureOperatorEndomorphismField g A hA x (a x)).toContinuousMultilinearMap)) := by
    intro x₀
    apply (TensorMultilinear.contMDiffAt_section_iff_apply _).mpr
    intro v hv
    have hf := Operator.contMDiffAt_freezeFirstTwo0S A (A.contMDiff x₀) v hv
    have ha := a.contMDiff.alternating_bundle_toMultilinear.contMDiffAt (x := x₀)
    have hi := contMDiffAt_inner0S g
      (fun x => Operator.freezeFirstTwo0S (A x) (fun i => v i x))
      (fun x => (a x).toContinuousMultilinearMap) hf ha
    have hs := (contMDiffAt_const (c := (-1 / 2 : ℝ))).mul hi
    refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    change curvatureOperatorEndomorphismAt g x ⟨A x, hA x⟩ (a x) (fun i => v i x) = _
    have hvec : (fun i => v i x) = ![v 0 x, v 1 x] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec, curvatureOperatorEndomorphismAt_apply_inner0S]
    simp only [Pi.mul_apply, hvec, twoFormTensorAt]
  have halt := hmulti.multilinear_bundle_alternatization
  simpa only
    [ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap]
    using halt

end DifferentialGeometry.Geometry.Curvature
