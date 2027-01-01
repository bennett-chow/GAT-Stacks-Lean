import IndexTheory.Geometry.TwoFormCurvaturePotentialAction
import DifferentialGeometry.Tensor.Mixed.Field
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections

/-! # Smooth tensor extension of the two-form curvature potential

The field applies normalized alternatization, the actual metric curvature
potential, and the canonical inclusion into covariant tensors. This is the
smooth extension by zero from alternating tensors.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance twoFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private def tensorPotentialAt (g : SmoothRiemannianMetric I M) (x : M) :
    TensorRSSpace 0 2 I x →L[ℝ] TensorRSSpace 0 2 I x := by
  let ev : TensorRSSpace 0 2 I x →ₗ[ℝ] (TangentSpace I x [×2]→L[ℝ] ℝ) :=
    { toFun := fun S => S (ContinuousMultilinearMap.constOfIsEmpty ℝ _ (1 : ℝ))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let emb : (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] TensorRSSpace 0 2 I x :=
    { toFun := fun α =>
        (MixedSection.eval₀ (F := E) (E := TangentSpace I) x).smulRight α.toContinuousMultilinearMap
      map_add' α β := by
        ext D v
        exact smul_add (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) (α v) (β v)
      map_smul' c α := by
        ext D v
        exact smul_comm (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) c (α v) }
  exact LinearMap.toContinuousLinearMap
    (emb.comp ((metricTwoFormCurvaturePotential g x).toLinearMap.comp
      (ContinuousMultilinearMap.alternatizationCLM.toLinearMap.comp ev)))

private theorem tensorPotentialAt_contMDiff (g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E →L[ℝ] TensorRSModel 0 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E →L[ℝ] TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z →L[ℝ] TensorRSSpace 0 2 I z)
        x (tensorPotentialAt g x)) := by
  apply Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := TensorRSModel 0 2 ℝ E) (V₁ := fun x : M => TensorRSSpace 0 2 I x)
    (F₂ := TensorRSModel 0 2 ℝ E) (V₂ := fun x : M => TensorRSSpace 0 2 I x)
  intro S
  exact (MixedSection.fromMultilinearSection ∞
    (AlternatingSection.toMultilinearSection
      (smoothTwoFormCurvaturePotential g
        ((MixedSection.toMultilinearSection ∞ S).alternatization)))).contMDiff


/-- The actual smooth tensor endomorphism induced by the two-form curvature potential. -/
def metricTensorTwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E →L[ℝ] TensorRSModel 0 2 ℝ E,
      (fun x : M => TensorRSSpace 0 2 I x →L[ℝ] TensorRSSpace 0 2 I x)⟯ :=
  ⟨tensorPotentialAt g, tensorPotentialAt_contMDiff g⟩

/-- The pointwise field uses the normalized alternating projection and the actual metric potential. -/
@[simp] theorem metricTensorTwoFormCurvaturePotential_apply
    (g : SmoothRiemannianMetric I M) (x : M) (S : TensorRSSpace 0 2 I x) :
    metricTensorTwoFormCurvaturePotential g x S =
      (MixedSection.eval₀ (𝕜 := ℝ) (F := E) (E := TangentSpace I) x).smulRight
        (show Tensor0SSpace 2 I x from
          (metricTwoFormCurvaturePotential g x
            (ContinuousMultilinearMap.alternatizationCLM
              (S (ContinuousMultilinearMap.constOfIsEmpty ℝ _ (1 : ℝ))))).toContinuousMultilinearMap) :=
  rfl

end IndexTheory
