import Continuation.SignatureHodgeCore.CovariantEnergy
import Continuation.SignaturePotentialResolvent.NativeResolvent
import Continuation.SignatureAlternatingH1.FormRange
import Continuation.SignatureAlternatingL2.TwoFormNorm
import Continuation.SignatureWeitzenbock.Weitzenbock

/-! The geometric Hodge Laplacian represents the native variational operator on smooth forms. -/
noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

omit [T2Space M] in
private theorem multilinear_smoothFormToTensor
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
    MixedSection.toMultilinearSection ∞ (smoothFormToTensor g α).toSection =
      AlternatingSection.toMultilinearSection α :=
  MixedSection.toMultilinearSection_fromMultilinearSection ∞ _

/-- In every degree the smooth alternating energy is the original L² pairing plus the
integral of the ordered metric pairing of the original covariant derivatives. -/
theorem smoothFormToAlternatingH1_inner_eq_add_integral
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α β : DifferentialForm I M k) :
    ⟪smoothFormToAlternatingH1 g k α, smoothFormToAlternatingH1 g k β⟫ =
      ⟪smoothFormToAlternatingL2 g k α, smoothFormToAlternatingL2 g k β⟫ +
        ∫ x, inner0S g x (k + 1)
          (metricNabla0S g (AlternatingSection.toMultilinearSection α) x)
          (metricNabla0S g (AlternatingSection.toMultilinearSection β) x)
          ∂riemannianVolumeMeasure I M g := by
  change ⟪((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 k) : TensorH1Compl g 0 k),
      ((⟨smoothFormToTensor g β⟩ : SmoothCcTensorH1 g 0 k) : TensorH1Compl g 0 k)⟫ =
    ⟪(smoothFormToTensor g α : TensorL2 0 k g), (smoothFormToTensor g β : TensorL2 0 k g)⟫ + _
  rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensorH1.inner_def, SmoothCcTensor.inner_def, tensorH1Inner_def]
  apply congrArg (_ + ·)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change tensorCovDerivPointwiseInner g 0 k (smoothFormToTensor g α) (smoothFormToTensor g β) x = _
  rw [tensorCovDerivPointwiseInner_eq_inner0S_metricNabla0S, multilinear_smoothFormToTensor,
    multilinear_smoothFormToTensor]

/-- The actual completed curvature potential acts on a smooth input by its smooth counterpart. -/
theorem alternatingL2TwoFormCurvaturePotential_smoothForm
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) :
    alternatingL2TwoFormCurvaturePotential g (smoothFormToAlternatingL2 g 2 α) =
      smoothFormToAlternatingL2 g 2 (smoothTwoFormCurvaturePotential g α) := by
  apply Subtype.ext
  exact tensorL2TwoFormCurvaturePotential_smoothFormToTensor g α

variable [BoundarylessManifold I M]

private theorem inner_metricHodgeLaplacian_smooth
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) :
    ⟪smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α),
        smoothFormToAlternatingL2 g 2 β⟫ =
      (∫ x, inner0S g x 3 (metricNabla0S g (AlternatingSection.toMultilinearSection α) x)
          (metricNabla0S g (AlternatingSection.toMultilinearSection β) x)
          ∂riemannianVolumeMeasure I M g) +
        ⟪smoothFormToAlternatingL2 g 2 (smoothTwoFormCurvaturePotential g α),
          smoothFormToAlternatingL2 g 2 β⟫ := by
  let A : Tensor0SField ∞ 2 (I := I) (M := M) := AlternatingSection.toMultilinearSection α
  let B : Tensor0SField ∞ 2 (I := I) (M := M) := AlternatingSection.toMultilinearSection β
  let W : Tensor0SField ∞ 2 (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection (smoothTwoFormCurvaturePotential g α)
  let D : Tensor0SField ∞ 2 (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection (metricHodgeLaplacianTwoForm g o α)
  let R := roughLap0SField g A
  have hw (x : M) : D x = W x - R x := by
    have h := congrArg (fun U : Tensor0SField ∞ 2 (I := I) (M := M) => U x)
      (metricHodgeLaplacianTwoForm_weitzenbock g o α)
    change D x = -R x + W x at h
    rw [h, sub_eq_add_neg, add_comm]
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hi (U : Tensor0SField ∞ 2 (I := I) (M := M)) :
      Integrable (fun x => inner0S g x 2 (U x) (B x)) (riemannianVolumeMeasure I M g) :=
    (contMDiff_inner0S g _ _ U.contMDiff B.contMDiff).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, inner0S g x 2 (D x) (B x) ∂riemannianVolumeMeasure I M g) =
      (∫ x, inner0S g x 2 (W x) (B x) ∂riemannianVolumeMeasure I M g) -
      ∫ x, inner0S g x 2 (R x) (B x) ∂riemannianVolumeMeasure I M g := by
    rw [← integral_sub (hi W) (hi R)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change inner0S g x 2 (D x) (B x) = _
    rw [hw x, inner0S_sub_left]
  rw [smoothFormToAlternatingL2_twoForm_inner, smoothFormToAlternatingL2_twoForm_inner]
  change (∫ x, inner0S g x 2 (D x) (B x) ∂riemannianVolumeMeasure I M g) =
    (∫ x, inner0S g x 3 (metricNabla0S g A x) (metricNabla0S g B x)
      ∂riemannianVolumeMeasure I M g) +
      ∫ x, inner0S g x 2 (W x) (B x) ∂riemannianVolumeMeasure I M g
  rw [integral_inner0S_metricNabla0S_eq_neg g A B, he]
  ring

/-- The smooth geometric Hodge Laplacian, with its unit mass term, represents the
original energy and curvature form against every completed alternating H¹ test. -/
theorem metricHodgeLaplacianTwoForm_weak
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (v : (tensorH1AlternatingProjection g 2).range) :
    ⟪smoothFormToAlternatingH1 g 2 α, v⟫ +
        ⟪alternatingL2TwoFormCurvaturePotential g (smoothFormToAlternatingL2 g 2 α),
          alternatingTensorInclusion g 2 v⟫ =
      ⟪smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α) +
          smoothFormToAlternatingL2 g 2 α, alternatingTensorInclusion g 2 v⟫ := by
  refine (smoothFormToAlternatingH1_denseRange g 2).induction_on v ?_ ?_
  · apply isClosed_eq
    · exact (continuous_const.inner continuous_id).add
        (continuous_const.inner (alternatingTensorInclusion g 2).continuous)
    · exact continuous_const.inner (alternatingTensorInclusion g 2).continuous
  · intro β
    rw [alternatingTensorInclusion_smoothFormToAlternatingH1,
      smoothFormToAlternatingH1_inner_eq_add_integral,
      alternatingL2TwoFormCurvaturePotential_smoothForm, inner_add_left,
      inner_metricHodgeLaplacian_smooth]
    ring

/-- At its actual coercive shift the variational solution recovers the given smooth form
in the original H¹ space from the shifted differential Hodge Laplacian. -/
theorem twoFormCurvatureShiftedSolution_metricHodgeLaplacian
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    twoFormCurvatureShiftedSolution g (smoothFormToAlternatingL2 g 2
      (metricHodgeLaplacianTwoForm g o α + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)) =
      smoothFormToAlternatingH1 g 2 α := by
  symm
  apply twoFormCurvatureShiftedSolution_unique
  intro v
  rw [alternatingTensorInclusion_smoothFormToAlternatingH1, map_add, map_smul,
    inner_add_left]
  rw [real_inner_smul_left (smoothFormToAlternatingL2 g 2 α) (alternatingTensorInclusion g 2 v)
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)]
  have h := metricHodgeLaplacianTwoForm_weak g o α v
  rw [inner_add_left] at h
  linarith

/-- On smooth inputs the original alternating L² resolvent inverts the shifted geometric
Hodge Laplacian with the same curvature shift as the original energy solution. -/
theorem twoFormCurvatureShiftedResolvent_metricHodgeLaplacian
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2
      (metricHodgeLaplacianTwoForm g o α + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)) =
      smoothFormToAlternatingL2 g 2 α := by
  rw [twoFormCurvatureShiftedResolvent_eq, ContinuousLinearMap.comp_apply,
    twoFormCurvatureShiftedSolution_metricHodgeLaplacian,
    alternatingTensorInclusion_smoothFormToAlternatingH1]

end IndexTheory.Analysis
