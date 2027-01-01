import IndexTheory.Geometry.FormCurvatureTrace
import IndexTheory.Analysis.AlternatingSobolevProjection
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.HomTensor.LocalValues

/-! # The smooth all-degree Hodge curvature potential

The field is the actual curvature contraction, extended by the normalized
alternating projection on both sides. Its action is tied to that construction.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

private def formToCovariantTensor (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] Tensor0SField (I := I) (M := M) (n := ∞) k where
  toFun α := AlternatingSection.toMultilinearSection α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def covariantTensorToForm (k : ℕ) :
    Tensor0SField (I := I) (M := M) (n := ∞) k →ₗ[ℝ] DifferentialForm I M k where
  toFun A := ⟨fun x => ContinuousMultilinearMap.alternatizationCLM (A x),
    A.contMDiff.multilinear_bundle_alternatization⟩
  map_add' A B := by
    apply ContMDiffSection.ext
    intro x
    exact map_add ContinuousMultilinearMap.alternatizationCLM (A x) (B x)
  map_smul' c A := by
    apply ContMDiffSection.ext
    intro x
    exact map_smul ContinuousMultilinearMap.alternatizationCLM c (A x)

/-- Smooth form curvature action, using the actual induced curvature and
normalized alternation. -/
def smoothFormCurvaturePotential (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  (covariantTensorToForm k).comp ((metricCurvatureTraceSum g k).comp (formToCovariantTensor k))

private def tensorCurvatureAction (g : SmoothRiemannianMetric I M) (k : ℕ) :
    SmoothCcTensor g 0 k →ₗ[ℝ] SmoothCcTensor g 0 k :=
  (Analysis.smoothFormToTensor g).comp
    ((smoothFormCurvaturePotential g k).comp (Analysis.smoothTensorAlternatingForm g))

private theorem tensorCurvatureAction_value_local (g : SmoothRiemannianMetric I M)
    (k : ℕ) (A B : SmoothCcTensor g 0 k) (x : M)
    (h : A.toSection x = B.toSection x) :
    (tensorCurvatureAction g k A).toSection x = (tensorCurvatureAction g k B).toSection x := by
  have hform : Analysis.smoothTensorAlternatingForm g A x =
      Analysis.smoothTensorAlternatingForm g B x := by
    change ContinuousMultilinearMap.alternatizationCLM (A.toSection x _) =
      ContinuousMultilinearMap.alternatizationCLM (B.toSection x _)
    rw [h]
  have htrace := metricCurvatureTraceSum_congr g k
    (AlternatingSection.toMultilinearSection (Analysis.smoothTensorAlternatingForm g A))
    (AlternatingSection.toMultilinearSection (Analysis.smoothTensorAlternatingForm g B)) x
    (congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hform)
  ext D v
  change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) •
      (ContinuousMultilinearMap.alternatizationCLM
        (metricCurvatureTraceSum g k
          (AlternatingSection.toMultilinearSection (Analysis.smoothTensorAlternatingForm g A)) x)) v =
    (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) •
      (ContinuousMultilinearMap.alternatizationCLM
        (metricCurvatureTraceSum g k
          (AlternatingSection.toMultilinearSection (Analysis.smoothTensorAlternatingForm g B)) x)) v
  rw [htrace]

private theorem exists_tensorCurvatureField (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ Q : HomTensorRSField (E := E) (M := M) 0 k k I,
      ∀ A : SmoothCcTensor g 0 k,
        tensorCurvatureAction g k A = homTensorRSFieldApply g 0 k k Q A := by
  apply exists_value_local_homTensorRSFieldApply g 0 k k (tensorCurvatureAction g k)
  · intro A B x
    rw [map_add]
    rfl
  · intro c A x
    rw [map_smul]
    rfl
  · exact tensorCurvatureAction_value_local g k

/-- The smooth tensor endomorphism obtained from the actual all-degree curvature
contraction by orthogonal alternating extension. -/
def metricTensorFormCurvaturePotential (g : SmoothRiemannianMetric I M) (k : ℕ) :
    HomTensorRSField (E := E) (M := M) 0 k k I :=
  (exists_tensorCurvatureField g k).choose

/-- The tensor field realizes exactly the geometrically constructed curvature
action on normalized alternating tensors. -/
theorem metricTensorFormCurvaturePotential_apply (g : SmoothRiemannianMetric I M)
    (k : ℕ) (A : SmoothCcTensor g 0 k) :
    homTensorRSFieldApply g 0 k k (metricTensorFormCurvaturePotential g k) A =
      Analysis.smoothFormToTensor g
        (smoothFormCurvaturePotential g k (Analysis.smoothTensorAlternatingForm g A)) :=
  ((exists_tensorCurvatureField g k).choose_spec A).symm

/-- On an actual form the tensor field has precisely its smooth curvature value. -/
theorem metricTensorFormCurvaturePotential_smoothForm (g : SmoothRiemannianMetric I M)
    (k : ℕ) (α : DifferentialForm I M k) :
    homTensorRSFieldApply g 0 k k (metricTensorFormCurvaturePotential g k)
      (Analysis.smoothFormToTensor g α) =
        Analysis.smoothFormToTensor g (smoothFormCurvaturePotential g k α) := by
  rw [metricTensorFormCurvaturePotential_apply,
    Analysis.smoothTensorAlternatingForm_smoothFormToTensor]

/-- The actual smooth curvature extension commutes with normalized alternation. -/
theorem metricTensorFormCurvaturePotential_alternatingProjection
    (g : SmoothRiemannianMetric I M) (k : ℕ) (A : SmoothCcTensor g 0 k) :
    Analysis.smoothAlternatingProjection g k
        (homTensorRSFieldApply g 0 k k (metricTensorFormCurvaturePotential g k) A) =
      homTensorRSFieldApply g 0 k k (metricTensorFormCurvaturePotential g k)
        (Analysis.smoothAlternatingProjection g k A) := by
  rw [metricTensorFormCurvaturePotential_apply,
    Analysis.smoothAlternatingProjection_smoothFormToTensor,
    ← Analysis.smoothFormToTensor_smoothTensorAlternatingForm,
    metricTensorFormCurvaturePotential_smoothForm]

end IndexTheory
