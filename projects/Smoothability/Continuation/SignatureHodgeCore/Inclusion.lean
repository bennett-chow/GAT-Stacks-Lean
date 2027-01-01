import Continuation.SignatureHodgeCore.CovariantEnergy
import Continuation.SignatureAlternatingH1.Inclusion
import Continuation.SignatureAlternatingL2.MixedRetraction

/-! Faithfulness of the original completed covariant and alternating tensor inclusions. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

omit [BoundarylessManifold I M] in
private theorem smooth_pair_integral (g : SmoothRiemannianMetric I M) {k : ℕ}
    (S T : SmoothCcTensor g 0 k) :
    ⟪(S : TensorL2 0 k g), (T : TensorL2 0 k g)⟫ =
      ∫ x, inner0S g x k (MixedSection.toMultilinearSection ∞ S.toSection x)
        (MixedSection.toMultilinearSection ∞ T.toSection x) ∂riemannianVolumeMeasure I M g := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def, tensorL2Inner]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    tensorInnerPointwise_zero_upper_eq_inner0S g k x (S.toSection x) (T.toSection x)

private theorem exists_smooth_pair_representative (g : SmoothRiemannianMetric I M) {k : ℕ}
    (S : SmoothCcTensorH1 g 0 k) :
    ∃ f : TensorL2 0 k g, ∀ w : TensorH1Compl g 0 k,
      ⟪(S : TensorH1Compl g 0 k), w⟫ = ⟪f, TensorH1ComplToTensorL2 g 0 k w⟫ := by
  let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
  let R : SmoothCcTensor g 0 k :=
    ⟨MixedSection.fromMultilinearSection ∞ (roughLap0SField g A),
      HasCompactSupport.of_compactSpace _⟩
  refine ⟨(S.toCcTensor : TensorL2 0 k g) - (R : TensorL2 0 k g), fun w => ?_⟩
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner continuous_id)
            (continuous_const.inner (TensorH1ComplToTensorL2 g 0 k).continuous)
  | ih T =>
    rw [← smoothToTensorH1Compl_apply g 0 k T, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
      smoothToTensorH1Compl_apply, UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def,
      tensorH1Inner_def, inner_sub_left, smooth_pair_integral g R T.toCcTensor,
      UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
    let B := MixedSection.toMultilinearSection ∞ T.toCcTensor.toSection
    have he : (∫ x, tensorCovDerivPointwiseInner g 0 k S.toCcTensor T.toCcTensor x
        ∂riemannianVolumeMeasure I M g) =
        ∫ x, inner0S g x (k+1) (metricNabla0S g A x) (metricNabla0S g B x)
          ∂riemannianVolumeMeasure I M g :=
      integral_congr_ae (Filter.Eventually.of_forall
        (tensorCovDerivPointwiseInner_eq_inner0S_metricNabla0S g k S.toCcTensor T.toCcTensor))
    have hR : MixedSection.toMultilinearSection ∞ R.toSection = roughLap0SField g A :=
      MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
    rw [he, integral_inner0S_metricNabla0S_eq_neg g A B, hR, sub_eq_add_neg]
    rfl

/-- The original completed H¹-to-L² inclusion is injective in every covariant tensor degree. -/
theorem TensorH1ComplToTensorL2_injective_covariant (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (TensorH1ComplToTensorL2 g 0 k) := by
  intro u v h
  apply ext_inner_left ℝ
  intro w
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_id.inner continuous_const)
            (continuous_id.inner continuous_const)
  | ih S =>
    obtain ⟨f, hf⟩ := exists_smooth_pair_representative g S
    rw [hf, hf, h]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace IndexTheory.Analysis
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- The original range-restricted H¹ inclusion is faithful in every alternating degree. -/
theorem alternatingTensorInclusion_injective (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (alternatingTensorInclusion g k) := by
  intro u v h
  exact Subtype.ext (TensorH1ComplToTensorL2_injective_covariant g k (congrArg Subtype.val h))

end IndexTheory.Analysis
