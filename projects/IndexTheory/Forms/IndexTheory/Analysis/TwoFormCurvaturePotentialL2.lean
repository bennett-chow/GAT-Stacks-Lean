import IndexTheory.Analysis.AlternatingSobolevProjection
import IndexTheory.Geometry.TensorTwoFormCurvaturePotential
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import DifferentialGeometry.Bundle.HomNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.TensorRSContRiemannianBundle
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing

/-! # Bounded symmetric L² realization of the two-form curvature potential

The endomorphism extends the actual metric curvature potential and vanishes on
the orthogonal complement of alternating tensors. Compactness supplies its bound
in the Riemannian tensor norm; the degree-two exterior normalization cancels in
this degree-preserving symmetry statement.
-/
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

private theorem smoothTensorPotential_toSection
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2) (x : M) :
    (smoothTensorPotential g S).toSection x = metricTensorTwoFormCurvaturePotential g x (S.toSection x) := rfl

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

private theorem smoothTensorPotential_norm_le
    (g : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace 0 2 I x),
      riemannianFiberNormSq g 0 2 x (metricTensorTwoFormCurvaturePotential g x v) ≤
        C * riemannianFiberNormSq g 0 2 x v)
    (S : SmoothCcTensor g 0 2) :
    ‖smoothTensorPotential g S‖ ≤ Real.sqrt C * ‖S‖ := by
  have hnorm (T : SmoothCcTensor g 0 2) :
      ‖T‖ ^ 2 = ∫ x, tensorInnerPointwise g 0 2 x (T.toFun x) (T.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_def]
    rfl
  have hsquare : ‖smoothTensorPotential g S‖ ^ 2 ≤ C * ‖S‖ ^ 2 := by
    rw [hnorm, hnorm, ← integral_const_mul]
    refine integral_mono (SmoothCcTensor.integrable_inner_cross _ _)
      ((SmoothCcTensor.integrable_inner_cross S S).const_mul C) ?_
    intro x
    have h := hbound x (S.toSection x)
    simp only [riemannianFiberNormSq_eq_tensorInnerPointwise] at h
    simpa only [SmoothCcTensor.toFun_apply, smoothTensorPotential_toSection] using h
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg S))
  simpa only [mul_pow, Real.sq_sqrt hC] using hsquare

private local instance tensorPotential_riemannianNorm
    [h : Bundle.RiemannianBundle (fun x : M => TensorRSSpace 0 2 I x)] (x : M) :
    NormedAddCommGroup (TensorRSSpace 0 2 I x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology
    (h.g.continuousAt x) (h.g.isVonNBounded x)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
private theorem tensorPotential_bound (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v : TensorRSSpace 0 2 I x),
      riemannianFiberNormSq g 0 2 x (metricTensorTwoFormCurvaturePotential g x v) ≤
        C * riemannianFiberNormSq g 0 2 x v := by
  let : Bundle.RiemannianBundle (fun x : M => TensorRSSpace 0 2 I x) :=
    tensorRSRiemannianBundle g 0 2
  have hcont : Continuous (fun x : M => ‖metricTensorTwoFormCurvaturePotential g x‖) :=
    (metricTensorTwoFormCurvaturePotential g).contMDiff.continuous.hom_bundle_opNorm
  obtain ⟨C, hC⟩ := (isCompact_range (hcont.pow 2)).bddAbove
  have hself (x : M) (v : TensorRSSpace 0 2 I x) :
      riemannianFiberNormSq g 0 2 x v = ‖v‖ ^ 2 := by
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise,
      ← DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
    change (inner ℝ v v : ℝ) = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  refine ⟨max C 0, le_max_right _ _, fun x v => ?_⟩
  rw [hself, hself]
  calc
    ‖metricTensorTwoFormCurvaturePotential g x v‖ ^ 2 ≤ (‖metricTensorTwoFormCurvaturePotential g x‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((metricTensorTwoFormCurvaturePotential g x).le_opNorm v) 2
    _ = ‖metricTensorTwoFormCurvaturePotential g x‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
    _ ≤ max C 0 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self x)).trans (le_max_left _ _))
        (sq_nonneg _)

private def smoothTensorPotentialCLM (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 2 →L[ℝ] SmoothCcTensor g 0 2 :=
  (smoothTensorPotential g).mkContinuous (Real.sqrt (tensorPotential_bound g).choose)
    (smoothTensorPotential_norm_le g (tensorPotential_bound g).choose_spec.1
      (tensorPotential_bound g).choose_spec.2)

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
      (twoFormMetricData g x).inner (α x) (β x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval (γ : DifferentialForm I M 2) :
      (smoothFormToTensor g γ).toSection x (unitZeroSec (I := I) (M := M) x) =
        (γ x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (γ x) v = (γ x) v
    rw [hu, one_smul]
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
    tensorInnerPointwise_eq_inner0S, twoFormMetricData_inner, heval, heval]
  rfl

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
