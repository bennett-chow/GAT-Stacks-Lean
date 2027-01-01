import Continuation.SignatureHodgeCore.CovariantEnergy
import Continuation.SignatureTensorObservation.UniformGradient

/-! Scalar observations on the original dense tensor H¹ space and its intrinsic energy. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Evaluate a smooth covariant tensor against one fixed smooth test in the original metric. -/
def smoothTensorObservation (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) : SmoothCcTensorH1 g 0 k →ₗ[ℝ] (M → ℝ) where
  toFun S x := inner0S g x k (MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection x) (B x)
  map_add' S T := by
    funext x
    exact inner0S_add_left g x k _ _ _
  map_smul' c S := by
    funext x
    change inner0S g x k (c • MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection x) (B x) =
      c * inner0S g x k (MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection x) (B x)
    exact congrArg (fun L : Module.Dual ℝ (Tensor0SSpace k I x) => L (B x))
      ((tensor0SMetricData g x k).flat.map_smul c _)

theorem contMDiff_smoothTensorObservation (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (S : SmoothCcTensorH1 g 0 k) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (smoothTensorObservation g B S) :=
  contMDiff_inner0S g _ _ (MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection).contMDiff
    B.contMDiff

/-- The original tensor H¹ norm equals the integrated sum of the original covariant
value and derivative energies on a compact base, also in degree zero. -/
theorem norm_sq_smoothCcTensorH1_covariant [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : ℕ} (S : SmoothCcTensorH1 g 0 k) :
    let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
    ‖S‖ ^ 2 = ∫ x, normSq0S g x k (A x) + normSq0S g x (k+1) (metricNabla0S g A x)
      ∂riemannianVolumeMeasure I M g := by
  let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
  let D := metricNabla0S g A
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hA := (contMDiff_inner0S g _ _ A.contMDiff A.contMDiff).continuous
  have hD := (contMDiff_inner0S g _ _ D.contMDiff D.contMDiff).continuous
  dsimp only
  change _ = ∫ x, inner0S g x k (A x) (A x) + inner0S g x (k + 1) (D x) (D x)
    ∂riemannianVolumeMeasure I M g
  rw [SmoothCcTensorH1.norm_sq_eq_inner_self, tensorH1Inner_def, tensorL2Inner]
  rw [integral_add (hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => tensorInnerPointwise_zero_upper_eq_inner0S g k x
      (S.toCcTensor.toSection x) (S.toCcTensor.toSection x)
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall
      (tensorCovDerivPointwiseInner_eq_inner0S_metricNabla0S g k S.toCcTensor S.toCcTensor)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
