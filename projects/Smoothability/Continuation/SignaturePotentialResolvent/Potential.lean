import Continuation.SignaturePotentialResolvent.MetricBound
import Continuation.SignatureAlternatingL2.FormRange
import Continuation.SignatureTensorL2.TwoFormNorm
import Continuation.SignatureResidualIntegral.MetricIntegral

/-! The original bounded symmetric curvature potential on the actual tensor and alternating L2. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold Topology ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance twoFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M]

private def smoothTensorPotential (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 2 →ₗ[ℝ] SmoothCcTensor g 0 2 :=
  (smoothFormToTensor g).comp
    ((smoothTwoFormCurvaturePotential g).comp (smoothTensorAlternatingForm g))

private theorem smoothTensorPotential_projection_left
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) :
    smoothAlternatingProjection g 2 (smoothTensorPotential g S) = smoothTensorPotential g S := by
  exact smoothAlternatingProjection_smoothFormToTensor g 2 _

private theorem smoothTensorPotential_projection_right
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) :
    smoothTensorPotential g (smoothAlternatingProjection g 2 S) = smoothTensorPotential g S := by
  rw [← smoothFormToTensor_smoothTensorAlternatingForm g 2 S]
  simp only [smoothTensorPotential, LinearMap.comp_apply,
    smoothTensorAlternatingForm_smoothFormToTensor]

private theorem smoothTensorPotential_form
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) :
    smoothTensorPotential g (smoothFormToTensor g α) =
      smoothFormToTensor g (smoothTwoFormCurvaturePotential g α) := by
  simp only [smoothTensorPotential, LinearMap.comp_apply,
    smoothTensorAlternatingForm_smoothFormToTensor]

private theorem tensorPotential_bound (g : SmoothRiemannianMetric I M) :
    ∃ C ≥ 0, ∀ S : SmoothCcTensor g 0 2,
      ‖smoothTensorPotential g S‖ ≤ Real.sqrt C * ‖S‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormMetric_endomorphism_bound g
    (metricTwoFormCurvaturePotential g)
  have hnorm (α : DifferentialForm I M 2) :
      ‖smoothFormToTensor g α‖ ^ 2 =
        ∫ x, (twoFormMetricData g x).inner (α x) (α x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    simpa only [UniformSpace.Completion.norm_coe] using norm_sq_smoothFormToTensor_coe g α
  have hforms (α : DifferentialForm I M 2) :
      ‖smoothFormToTensor g (smoothTwoFormCurvaturePotential g α)‖ ≤
        Real.sqrt C * ‖smoothFormToTensor g α‖ := by
    have hsq : ‖smoothFormToTensor g (smoothTwoFormCurvaturePotential g α)‖ ^ 2 ≤
        C * ‖smoothFormToTensor g α‖ ^ 2 := by
      rw [hnorm, hnorm, ← integral_const_mul]
      exact integral_mono
        (integrable_twoFormMetric_self g (smoothTwoFormCurvaturePotential g α).contMDiff.continuous)
        ((integrable_twoFormMetric_self g α.contMDiff.continuous).const_mul C)
        (fun x => hbound x (α x))
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))
    simpa only [mul_pow, Real.sq_sqrt hC] using hsq
  refine ⟨C, hC, fun S => ?_⟩
  have hp : ‖smoothAlternatingProjection g 2 S‖ ≤ ‖S‖ := by
    simpa only [tensorL2AlternatingProjection_coe, UniformSpace.Completion.norm_coe] using
      tensorL2AlternatingProjection_norm_le g 2 (S : TensorL2 0 2 g)
  have hh := hforms (smoothTensorAlternatingForm g S)
  rw [smoothFormToTensor_smoothTensorAlternatingForm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg C))

private def smoothTensorPotentialCLM (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 2 →L[ℝ] SmoothCcTensor g 0 2 :=
  (smoothTensorPotential g).mkContinuous (Real.sqrt (tensorPotential_bound g).choose)
    (tensorPotential_bound g).choose_spec.2

/-- The bounded tensor L² extension of the actual two-form curvature potential,
zero on the orthogonal complement of the alternating range. -/
def tensorL2TwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    TensorL2 0 2 g →L[ℝ] TensorL2 0 2 g :=
  (smoothTensorPotentialCLM g).completion

private theorem tensorL2TwoFormCurvaturePotential_coe
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) :
    tensorL2TwoFormCurvaturePotential g (S : TensorL2 0 2 g) =
      (smoothTensorPotential g S : TensorL2 0 2 g) :=
  ContinuousLinearMap.completion_apply_coe (smoothTensorPotentialCLM g) S

/-- The completed operator agrees with the geometric potential on actual smooth forms. -/
@[simp] theorem tensorL2TwoFormCurvaturePotential_smoothFormToTensor
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) :
    tensorL2TwoFormCurvaturePotential g (smoothFormToTensor g α : TensorL2 0 2 g) =
      (smoothFormToTensor g (smoothTwoFormCurvaturePotential g α) : TensorL2 0 2 g) := by
  rw [tensorL2TwoFormCurvaturePotential_coe, smoothTensorPotential_form]

/-- The curvature potential takes values in the alternating tensor range. -/
theorem tensorL2TwoFormCurvaturePotential_projection_left
    (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 2).comp (tensorL2TwoFormCurvaturePotential g) =
      tensorL2TwoFormCurvaturePotential g := by
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorL2AlternatingProjection g 2).continuous.comp
        (tensorL2TwoFormCurvaturePotential g).continuous)
      (tensorL2TwoFormCurvaturePotential g).continuous
  | ih S =>
    simp only [ContinuousLinearMap.comp_apply, tensorL2TwoFormCurvaturePotential_coe,
      tensorL2AlternatingProjection_coe, smoothTensorPotential_projection_left]

/-- The curvature potential vanishes on the orthogonal complement of alternating tensors. -/
theorem tensorL2TwoFormCurvaturePotential_projection_right
    (g : SmoothRiemannianMetric I M) :
    (tensorL2TwoFormCurvaturePotential g).comp (tensorL2AlternatingProjection g 2) =
      tensorL2TwoFormCurvaturePotential g := by
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorL2TwoFormCurvaturePotential g).continuous.comp
        (tensorL2AlternatingProjection g 2).continuous)
      (tensorL2TwoFormCurvaturePotential g).continuous
  | ih S =>
    simp only [ContinuousLinearMap.comp_apply, tensorL2TwoFormCurvaturePotential_coe,
      tensorL2AlternatingProjection_coe, smoothTensorPotential_projection_right]

omit [T2Space M] in
private theorem smoothFormToTensor_inner_pointwise
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 2) (x : M) :
    tensorInnerPointwise g 0 2 x ((smoothFormToTensor g α).toFun x)
      ((smoothFormToTensor g β).toFun x) =
      (twoFormMetricData g x).inner (α x) (β x) :=
  tensorInnerPointwise_smoothFormToTensor g α β x

private theorem smoothFormPotential_inner
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 2) :
    ⟪smoothFormToTensor g (smoothTwoFormCurvaturePotential g α), smoothFormToTensor g β⟫_ℝ =
      ⟪smoothFormToTensor g α, smoothFormToTensor g (smoothTwoFormCurvaturePotential g β)⟫_ℝ := by
  rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smoothFormToTensor_inner_pointwise, smoothFormToTensor_inner_pointwise]
  exact metricTwoFormCurvaturePotential_isSymmetric g x (α x) (β x)

private theorem smoothAlternatingProjection_inner
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 2) :
    ⟪smoothAlternatingProjection g 2 S, T⟫_ℝ =
      ⟪S, smoothAlternatingProjection g 2 T⟫_ℝ := by
  have h := (tensorL2AlternatingProjection_isStarProjection g 2).isSelfAdjoint.isSymmetric
    (S : TensorL2 0 2 g) (T : TensorL2 0 2 g)
  simpa only [ContinuousLinearMap.coe_coe, tensorL2AlternatingProjection_coe,
    UniformSpace.Completion.inner_coe] using h

private theorem smoothTensorPotential_inner
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 2) :
    ⟪smoothTensorPotential g S, T⟫_ℝ = ⟪S, smoothTensorPotential g T⟫_ℝ := by
  calc
    ⟪smoothTensorPotential g S, T⟫_ℝ =
        ⟪smoothAlternatingProjection g 2 (smoothTensorPotential g S), T⟫_ℝ := by
      rw [smoothTensorPotential_projection_left]
    _ = ⟪smoothTensorPotential g S, smoothAlternatingProjection g 2 T⟫_ℝ :=
      smoothAlternatingProjection_inner g _ _
    _ = ⟪smoothAlternatingProjection g 2 S, smoothTensorPotential g T⟫_ℝ := by
      rw [← smoothFormToTensor_smoothTensorAlternatingForm g 2 S,
        ← smoothFormToTensor_smoothTensorAlternatingForm g 2 T]
      exact smoothFormPotential_inner g _ _
    _ = ⟪S, smoothAlternatingProjection g 2 (smoothTensorPotential g T)⟫_ℝ :=
      smoothAlternatingProjection_inner g _ _
    _ = ⟪S, smoothTensorPotential g T⟫_ℝ := by
      rw [smoothTensorPotential_projection_left]

/-- The bounded L² curvature-potential realization is symmetric. -/
theorem tensorL2TwoFormCurvaturePotential_isSymmetric
    (g : SmoothRiemannianMetric I M) : (tensorL2TwoFormCurvaturePotential g).IsSymmetric := by
  intro u v
  refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
  · exact isClosed_eq
      (((tensorL2TwoFormCurvaturePotential g).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner
        ((tensorL2TwoFormCurvaturePotential g).continuous.comp continuous_snd))
  · intro S T
    simpa only [ContinuousLinearMap.coe_coe, tensorL2TwoFormCurvaturePotential_coe,
      UniformSpace.Completion.inner_coe] using smoothTensorPotential_inner g S T

private theorem tensorPotential_mapsTo
    (g : SmoothRiemannianMetric I M) :
    ∀ x ∈ (tensorL2AlternatingProjection g 2).range,
      tensorL2TwoFormCurvaturePotential g x ∈ (tensorL2AlternatingProjection g 2).range := by
  intro x _
  refine ⟨tensorL2TwoFormCurvaturePotential g x, ?_⟩
  exact congrArg (fun A : TensorL2 0 2 g →L[ℝ] TensorL2 0 2 g => A x)
    (tensorL2TwoFormCurvaturePotential_projection_left g)

/-- The actual bounded curvature potential on the canonical alternating L² range. -/
def alternatingL2TwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  (tensorL2TwoFormCurvaturePotential g).restrict (tensorPotential_mapsTo g)

@[simp] theorem alternatingL2TwoFormCurvaturePotential_coe
    (g : SmoothRiemannianMetric I M) (u : (tensorL2AlternatingProjection g 2).range) :
    (alternatingL2TwoFormCurvaturePotential g u : TensorL2 0 2 g) =
      tensorL2TwoFormCurvaturePotential g (u : TensorL2 0 2 g) := rfl

/-- The range restriction commutes with its canonical subtype inclusion. -/
theorem alternatingL2TwoFormCurvaturePotential_subtypeL
    (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 2).range.subtypeL.comp
        (alternatingL2TwoFormCurvaturePotential g) =
      (tensorL2TwoFormCurvaturePotential g).comp
        (tensorL2AlternatingProjection g 2).range.subtypeL := by
  ext u
  rfl

/-- Symmetry is preserved on the actual alternating L² space. -/
theorem alternatingL2TwoFormCurvaturePotential_isSymmetric
    (g : SmoothRiemannianMetric I M) :
    (alternatingL2TwoFormCurvaturePotential g).IsSymmetric := by
  intro u v
  exact tensorL2TwoFormCurvaturePotential_isSymmetric g (u : TensorL2 0 2 g) (v : TensorL2 0 2 g)

end IndexTheory.Analysis
