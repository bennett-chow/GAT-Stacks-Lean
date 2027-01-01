import IndexTheory.Connection.HodgeWeitzenbock
import IndexTheory.Connection.AlternatingRoughLaplacian
import IndexTheory.Geometry.TensorFormCurvaturePotential
import IndexTheory.Connection.CovariantTensorLaplacianBridge
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates

/-! # The geometric Hodge curvature identity on the actual tensor smooth core -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual curvature contraction of an alternating tensor is alternating;
the normalized projection in the smooth extension changes no form value. -/
theorem smoothFormCurvaturePotential_toMultilinearSection
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    AlternatingSection.toMultilinearSection (smoothFormCurvaturePotential g k α) =
      metricCurvatureTraceSum g k (AlternatingSection.toMultilinearSection α) := by
  apply DFunLike.ext
  intro x
  let A : Tensor0SField (I := I) (M := M) (n := ∞) k :=
    AlternatingSection.toMultilinearSection α
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) k => T x)
    (metricHodgeLaplacian_toMultilinearSection g k α)
  change (metricHodgeLaplacian g k α x).toContinuousMultilinearMap =
    (-1 : ℝ) • roughLap0SField g A x + metricCurvatureTraceSum g k A x at hw
  have hraw : metricCurvatureTraceSum g k A x =
      (show Tensor0SSpace k I x from (metricHodgeLaplacian g k α x).toContinuousMultilinearMap) + roughLap0SField g A x := by
    apply ContinuousMultilinearMap.ext
    intro v
    have hv := congrArg (fun T : Tensor0SSpace k I x => T v) hw
    change metricHodgeLaplacian g k α x v =
      (-1 : ℝ) * roughLap0SField g A x v + metricCurvatureTraceSum g k A x v at hv
    change metricCurvatureTraceSum g k A x v =
      metricHodgeLaplacian g k α x v + roughLap0SField g A x v
    linarith
  have hr := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) k => T x)
    (roughLap0SField_form_alternatization g α)
  change (ContinuousMultilinearMap.alternatizationCLM (roughLap0SField g A x)).toContinuousMultilinearMap =
    roughLap0SField g A x at hr
  change (ContinuousMultilinearMap.alternatizationCLM
    (metricCurvatureTraceSum g k A x)).toContinuousMultilinearMap = _
  rw [hraw]
  erw [map_add, ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap]
  change (metricHodgeLaplacian g k α x).toContinuousMultilinearMap +
    (ContinuousMultilinearMap.alternatizationCLM (roughLap0SField g A x)).toContinuousMultilinearMap = _
  rw [hr]
  exact hraw.symm

/-- The geometric Weitzenböck identity with its actual smooth form curvature
endomorphism, rather than a caller-supplied potential. -/
theorem metricHodgeLaplacian_weitzenbock
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    AlternatingSection.toMultilinearSection (metricHodgeLaplacian g k α) =
      (-1 : ℝ) • roughLap0SField g (AlternatingSection.toMultilinearSection α) +
        (show Tensor0SField (I := I) (M := M) (n := ∞) k from
          AlternatingSection.toMultilinearSection (smoothFormCurvaturePotential g k α)) := by
  rw [smoothFormCurvaturePotential_toMultilinearSection]
  exact metricHodgeLaplacian_toMultilinearSection g k α

omit [T2Space M] [I.Boundaryless] in
private theorem formTensor_section (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) :
    (Analysis.smoothFormToTensor g α).toSection =
      (show Tensor0SField (I := I) (M := M) (n := ∞) k from
        AlternatingSection.toMultilinearSection α).toTensorRSField ∞ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D •
      (α x).toContinuousMultilinearMap =
    tensor0SSpaceEvalScalar (I := I) x D • (α x).toContinuousMultilinearMap
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]

/-- The actual tensor connection Laplacian on smooth forms is the actual
curvature field minus the differential Hodge Laplacian, in every degree. -/
theorem rawTensorConnLapSmooth_smoothForm [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    rawTensorConnLapSmooth g 0 k (Analysis.smoothFormToTensor g α) =
      homTensorRSFieldApply g 0 k k (metricTensorFormCurvaturePotential g k)
        (Analysis.smoothFormToTensor g α) -
        Analysis.smoothFormToTensor g (metricHodgeLaplacian g k α) := by
  rw [metricTensorFormCurvaturePotential_smoothForm, ← map_sub]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, formTensor_section,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) k => T x v)
    (metricHodgeLaplacian_weitzenbock g k α)
  change metricHodgeLaplacian g k α x v =
    (-1 : ℝ) * roughLap0SField g (AlternatingSection.toMultilinearSection α) x v +
      smoothFormCurvaturePotential g k α x v at hw
  change tensor0SSpaceEvalScalar (I := I) x D *
      roughLap0SField g (AlternatingSection.toMultilinearSection α) x v =
    MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      (smoothFormCurvaturePotential g k α x v + (-1 : ℝ) * metricHodgeLaplacian g k α x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD]
  congr 1
  linarith

end IndexTheory
