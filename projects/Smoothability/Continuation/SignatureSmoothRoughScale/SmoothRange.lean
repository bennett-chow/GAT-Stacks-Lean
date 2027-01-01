import Continuation.SignatureHodgeCore.CovariantEnergy
import Continuation.SignatureHodgeRoughDomain.Domain
import Continuation.SignatureAlternatingL2.MixedRetraction

/-! Every smooth ordered covariant tensor has a smooth preimage under rough resolvent. -/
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

private theorem exists_smooth_pair_forcing (g : SmoothRiemannianMetric I M) {k : ℕ}
    (S : SmoothCcTensorH1 g 0 k) :
    ∃ T : SmoothCcTensor g 0 k, ∀ w : TensorH1Compl g 0 k,
      ⟪(S : TensorH1Compl g 0 k), w⟫ =
        ⟪SmoothCcTensor.toL2 T, TensorH1ComplToTensorL2 g 0 k w⟫ := by
  let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
  let R : SmoothCcTensor g 0 k :=
    ⟨MixedSection.fromMultilinearSection ∞ (roughLap0SField g A),
      HasCompactSupport.of_compactSpace _⟩
  refine ⟨S.toCcTensor - R, fun w => ?_⟩
  rw [map_sub, SmoothCcTensor.toL2_apply, SmoothCcTensor.toL2_apply]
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

/-- On every covariant degree the full rough resolvent has a smooth forcing term for
each given smooth tensor. The witness is its value minus its geometric connection Laplacian. -/
theorem exists_smooth_tensorResolventL2_preimage (g : SmoothRiemannianMetric I M)
    (k : ℕ) (S : SmoothCcTensor g 0 k) :
    ∃ T : SmoothCcTensor g 0 k, tensorResolventL2 g 0 k (SmoothCcTensor.toL2 T) =
      SmoothCcTensor.toL2 S := by
  let v : SmoothCcTensorH1 g 0 k := ⟨S⟩
  obtain ⟨T, hT⟩ := exists_smooth_pair_forcing g v
  have he : tensorResolvent g 0 k (SmoothCcTensor.toL2 T) = (v : TensorH1Compl g 0 k) := by
    apply ext_inner_right ℝ
    intro w
    rw [tensorResolvent_inner_eq_lpFunctional, hT w, real_inner_comm]
  refine ⟨T, ?_⟩
  rw [tensorResolventL2_apply, he, ← smoothToTensorH1Compl_apply,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
