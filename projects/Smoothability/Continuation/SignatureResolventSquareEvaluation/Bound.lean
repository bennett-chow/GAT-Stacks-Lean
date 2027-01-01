import Continuation.SignatureResolventSquareEvaluation.Regularity
import Continuation.SignatureContinuousObservation.Sobolev
import Continuation.SignatureBoundedSmoothObservation.Evaluation
import Continuation.SignatureNativeHeatSummability.FrameCover

/-! Uniform scalar and ordered-fiber estimates from the squared shifted Hodge resolvent. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry IndexTheory.Donaldson
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- Evaluation against a fixed smooth tensor is uniformly bounded after two shifted
resolvents, and reads the exact geometric pairing whenever the class has a smooth image. -/
theorem exists_bounded_shiftedResolventSq_observation (g : SmoothRiemannianMetric I M)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    let R := twoFormCurvatureShiftedResolvent g
    ∃ T : (tensorL2AlternatingProjection g 2).range →L[ℝ] C(M, ℝ),
      ∀ f (α : DifferentialForm I M 2), smoothFormToAlternatingL2 g 2 α = R (R f) →
        ∀ x, T f x = inner0S g x 2 (α x).toContinuousMultilinearMap (B x) := by
  let μ := riemannianVolumeMeasure I M g
  let _ : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let R := twoFormCurvatureShiftedResolvent g
  obtain ⟨O, hO⟩ := exists_tensorL2VolumeObservation g B
  let S := O.comp ((tensorL2AlternatingProjection g 2).range.subtypeL.comp (R.comp R))
  have hd : Module.finrank ℝ Model4 < 2 * 3 := by simp [Model4]
  have hc (f : (tensorL2AlternatingProjection g 2).range) : ∃ q : C(M, ℝ), S f =ᵐ[μ] q := by
    apply exists_continuous_volumeObservation_of_local_Wkp 3 hd g B O hO
      (R (R f) : TensorL2 0 2 g)
    intro a K hK ha Ω V hΩ hV hVΩ
    exact exists_W32_shiftedResolventSq_observation g a hK ha Ω hΩ f V hV hVΩ B
  obtain ⟨T, hT⟩ := exists_bounded_continuous_representatives μ S hc
  refine ⟨T, fun f α hα => ?_⟩
  let q := smoothTensorObservation g B ⟨smoothFormToTensor g α⟩
  have hq : Continuous q :=
    (contMDiff_smoothTensorObservation g B ⟨smoothFormToTensor g α⟩).continuous
  have hs : S f = O ((smoothFormToTensor g α : SmoothCcTensor g 0 2) : TensorL2 0 2 g) := by
    change O (R (R f) : TensorL2 0 2 g) = _
    rw [← hα, smoothFormToAlternatingL2_coe]
  have hae : (T f : M → ℝ) =ᵐ[μ] q := (hT f).symm.trans (hs ▸ hO (smoothFormToTensor g α))
  have he : (T f : M → ℝ) = q := ((T f).continuous.ae_eq_iff_eq μ hq).mp hae
  intro x
  rw [congrFun he x]
  change inner0S g x 2 (MixedSection.toMultilinearSection ∞ (smoothFormToTensor g α).toSection x)
    (B x) = _
  have hcore : MixedSection.toMultilinearSection ∞ (smoothFormToTensor g α).toSection =
      AlternatingSection.toMultilinearSection α :=
    MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
  rw [hcore]
  rfl

/-- A single constant controls all point evaluations in the actual ordered tensor metric.
In particular it applies with f equal to the second shifted graph derivative of a smooth
parametrix correction. -/
theorem exists_uniform_shiftedResolventSq_fiber_bound (g : SmoothRiemannianMetric I M) :
    let R := twoFormCurvatureShiftedResolvent g
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f (α : DifferentialForm I M 2),
      smoothFormToAlternatingL2 g 2 α = R (R f) → ∀ x,
        inner0S g x 2 (α x).toContinuousMultilinearMap (α x).toContinuousMultilinearMap ≤
          C * ‖f‖ ^ 2 := by
  classical
  obtain ⟨s, B, hB⟩ := exists_finite_metric_tensor_frame_bound g 2
  choose T hT using fun i => exists_bounded_shiftedResolventSq_observation g (B i)
  refine ⟨∑ i, ‖T i‖ ^ 2, Finset.sum_nonneg (fun _ _ => sq_nonneg _), fun f α hf x => ?_⟩
  refine (hB x (α x).toContinuousMultilinearMap).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← hT i f α hf x, ← mul_pow]
  have h := ((T i f).norm_coe_le_norm x).trans ((T i).le_opNorm f)
  have habs : |T i f x| ≤ ‖T i‖ * ‖f‖ := by simpa only [Real.norm_eq_abs] using h
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (T i f x))
    (mul_nonneg (norm_nonneg (T i)) (norm_nonneg f))).mpr habs

end IndexTheory.Analysis
