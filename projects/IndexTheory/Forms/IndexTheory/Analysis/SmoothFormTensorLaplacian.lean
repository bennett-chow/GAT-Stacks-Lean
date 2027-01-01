import IndexTheory.Analysis.SmoothCoreHodgeLaplacian
import IndexTheory.Analysis.SmoothOneFormEigenbasis
import Mathlib.Tactic.Linter

/-! # Laplace-type tensor realizations of the Hodge Laplacian -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff BigOperators RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem formTensor_section_eq (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) :
    (smoothFormToTensor g α).toSection =
      (show Tensor0SField (I := I) (M := M) (n := ∞) k from
        AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α).toTensorRSField ∞ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D •
      (α x).toContinuousMultilinearMap =
    tensor0SSpaceEvalScalar (I := I) x D • (α x).toContinuousMultilinearMap
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]

variable [T2Space M] [I.Boundaryless]

private theorem rawLap_formTensor_1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    rawTensorConnLapSmooth g 0 1 (smoothFormToTensor g α) =
      smoothFormToTensor g
        (smoothOneFormRicciPotential g α - metricHodgeLaplacianOneForm g o α) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, formTensor_section_eq,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) 1 => T x v)
    (metricHodgeLaplacianOneForm_weitzenbock g o α)
  change metricHodgeLaplacianOneForm g o α x v =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v) +
        smoothOneFormRicciPotential g α x v at hw
  change tensor0SSpaceEvalScalar (I := I) x D *
      (roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x v) =
    MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      (smoothOneFormRicciPotential g α x v + (-1 : ℝ) *
        metricHodgeLaplacianOneForm g o α x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD]
  congr 1
  linarith

/-- The canonical tensor inclusion realizes the actual one-form Hodge Laplacian
as its curvature potential minus the raw connection Laplacian. -/
theorem smoothFormToTensor_metricHodgeLaplacianOneForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    smoothFormToTensor g (metricHodgeLaplacianOneForm g o α) =
      homTensorRSFieldApply g 0 1 1 (metricTensorOneFormRicciPotential g)
        (smoothFormToTensor g α) -
      rawTensorConnLapSmooth g 0 1 (smoothFormToTensor g α) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  have hK : homTensorRSFieldApply g 0 1 1 (metricTensorOneFormRicciPotential g)
        (smoothFormToTensor g α) =
      smoothFormToTensor g (smoothOneFormRicciPotential g α) := by
    have he (S : SmoothCcTensor g 0 1) :
        homTensorRSFieldApply g 0 1 1 (metricTensorOneFormRicciPotential g) S =
          smoothFormToTensor g (smoothOneFormRicciPotential g (smoothTensorAlternatingForm g S)) := by
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      rfl
    rw [he, smoothTensorAlternatingForm_smoothFormToTensor]
  rw [hK, rawLap_formTensor_1, map_sub]
  abel

private theorem rawLap_formTensor_2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    rawTensorConnLapSmooth g 0 2 (smoothFormToTensor g α) =
      smoothFormToTensor g
        (smoothTwoFormCurvaturePotential g α - metricHodgeLaplacianTwoForm g o α) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, formTensor_section_eq,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) 2 => T x v)
    (metricHodgeLaplacianTwoForm_weitzenbock g o α)
  change metricHodgeLaplacianTwoForm g o α x v =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v) +
        smoothTwoFormCurvaturePotential g α x v at hw
  change tensor0SSpaceEvalScalar (I := I) x D *
      (roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x v) =
    MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      (smoothTwoFormCurvaturePotential g α x v + (-1 : ℝ) *
        metricHodgeLaplacianTwoForm g o α x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD]
  congr 1
  linarith

/-- The canonical tensor inclusion realizes the actual two-form Hodge Laplacian
as its curvature potential minus the raw connection Laplacian. -/
theorem smoothFormToTensor_metricHodgeLaplacianTwoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    smoothFormToTensor g (metricHodgeLaplacianTwoForm g o α) =
      homTensorRSFieldApply g 0 2 2 (metricTensorTwoFormCurvaturePotential g)
        (smoothFormToTensor g α) -
      rawTensorConnLapSmooth g 0 2 (smoothFormToTensor g α) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  have hK : homTensorRSFieldApply g 0 2 2 (metricTensorTwoFormCurvaturePotential g)
        (smoothFormToTensor g α) =
      smoothFormToTensor g (smoothTwoFormCurvaturePotential g α) := by
    have he (S : SmoothCcTensor g 0 2) :
        homTensorRSFieldApply g 0 2 2 (metricTensorTwoFormCurvaturePotential g) S =
          smoothFormToTensor g (smoothTwoFormCurvaturePotential g (smoothTensorAlternatingForm g S)) := by
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      rfl
    rw [he, smoothTensorAlternatingForm_smoothFormToTensor]
  rw [hK, rawLap_formTensor_2, map_sub]
  abel

end IndexTheory.Analysis
