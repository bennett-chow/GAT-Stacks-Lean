import IndexTheory.Connection.CovariantTensorLaplacianBridge
import IndexTheory.Connection.DifferentialWeitzenbockTwoForm
import IndexTheory.Analysis.TwoFormCurvatureResolvent
import IndexTheory.Analysis.SmoothFormAlternatingL2
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Basic

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [I.Boundaryless] in
private theorem smoothFormToTensor_toTensorRSField
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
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

private theorem rawTensorConnLapSmooth_smoothFormToTensor
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    rawTensorConnLapSmooth g 0 2 (smoothFormToTensor g α) =
      smoothFormToTensor g
        (smoothTwoFormCurvaturePotential g α - metricHodgeLaplacianTwoForm g o α) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, smoothFormToTensor_toTensorRSField,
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

private theorem smoothTensorH1_inner_eq_integral
    (g : SmoothRiemannianMetric I M) {s : ℕ} (T v : SmoothCcTensor g 0 s) :
    ⟪((⟨T⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s),
      ((⟨v⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s)⟫_ℝ =
    ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ +
      ∫ x, tensorCovDerivPointwiseInner g 0 s T v x
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def, tensorH1Inner_def]
  rw [show tensorL2Inner g 0 s
      (⟨T⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun
      (⟨v⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun =
        ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ by
    rw [UniformSpace.Completion.inner_coe]
    exact (SmoothCcTensor.inner_def _ _).symm]

private theorem smoothTensorH1_inner_eq
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) :
    ⟪((⟨T⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2),
      ((⟨v⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2)⟫_ℝ =
    ⟪(T : TensorL2 0 2 g), (v : TensorL2 0 2 g)⟫_ℝ -
      ⟪(rawTensorConnLapSmooth g 0 2 T : TensorL2 0 2 g), (v : TensorL2 0 2 g)⟫_ℝ := by
  rw [smoothTensorH1_inner_eq_integral,
    ← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner,
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_two]
  rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  rfl

/-- On the smooth core, the actual Hodge Laplacian represents the tensor H¹
form minus its L² mass term plus the canonical curvature potential. -/
theorem metricHodgeLaplacianTwoForm_tensorH1_pairing
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (v : TensorH1Compl g 0 2) :
    ⟪(smoothFormToTensor g (metricHodgeLaplacianTwoForm g o α) : TensorL2 0 2 g),
      TensorH1ComplToTensorL2 g 0 2 v⟫_ℝ =
    ⟪((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2), v⟫_ℝ -
      ⟪(smoothFormToTensor g α : TensorL2 0 2 g), TensorH1ComplToTensorL2 g 0 2 v⟫_ℝ +
      ⟪tensorL2TwoFormCurvaturePotential g (smoothFormToTensor g α : TensorL2 0 2 g),
        TensorH1ComplToTensorL2 g 0 2 v⟫_ℝ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_const.inner (TensorH1ComplToTensorL2 g 0 2).continuous)
      (((continuous_const.inner continuous_id).sub
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 2).continuous)).add
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 2).continuous))
  | ih S =>
    have h := smoothTensorH1_inner_eq g (smoothFormToTensor g α) S.toCcTensor
    rw [rawTensorConnLapSmooth_smoothFormToTensor g o α,
      map_sub, UniformSpace.Completion.coe_sub, inner_sub_left] at h
    rw [tensorL2TwoFormCurvaturePotential_smoothFormToTensor]
    rw [← smoothToTensorH1Compl_apply g 0 2 S,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, smoothToTensorH1Compl_apply]
    linarith

/-- The shifted variational resolvent inverts the actual differential Hodge
Laplacian, with its canonical coercive shift, on every smooth two-form. -/
theorem twoFormCurvatureShiftedResolvent_smoothForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    twoFormCurvatureShiftedResolvent g
      (smoothFormToAlternatingL2 g 2
        (metricHodgeLaplacianTwoForm g o α +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)) =
      smoothFormToAlternatingL2 g 2 α := by
  let S : SmoothCcTensorH1 g 0 2 := ⟨smoothFormToTensor g α⟩
  let u : (tensorH1AlternatingProjection g 2).range :=
    ⟨(S : TensorH1Compl g 0 2), ⟨(S : TensorH1Compl g 0 2), by
      change tensorH1AlternatingProjection g 2 (S : TensorH1Compl g 0 2) =
        (S : TensorH1Compl g 0 2)
      rw [tensorH1AlternatingProjection_coe]
      apply congrArg (fun T : SmoothCcTensorH1 g 0 2 => (T : TensorH1Compl g 0 2))
      apply SmoothCcTensorH1.ext
      exact (smoothAlternatingH1Projection_toCcTensor g 2 S).trans
        (smoothAlternatingProjection_smoothFormToTensor g 2 α)⟩⟩
  have hj : TensorH1ComplToTensorL2 g 0 2 (S : TensorH1Compl g 0 2) =
      (smoothFormToTensor g α : TensorL2 0 2 g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 2 S
  have hu : u = twoFormCurvatureShiftedSolution g
      (smoothFormToAlternatingL2 g 2
        (metricHodgeLaplacianTwoForm g o α +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)) := by
    apply twoFormCurvatureShiftedSolution_unique
    intro v
    have h := metricHodgeLaplacianTwoForm_tensorH1_pairing g o α
      (v : TensorH1Compl g 0 2)
    change ⟪(S : TensorH1Compl g 0 2), (v : TensorH1Compl g 0 2)⟫_ℝ +
        ⟪tensorL2TwoFormCurvaturePotential g
          (TensorH1ComplToTensorL2 g 0 2 (S : TensorH1Compl g 0 2)),
          TensorH1ComplToTensorL2 g 0 2 (v : TensorH1Compl g 0 2)⟫_ℝ +
        ‖alternatingL2TwoFormCurvaturePotential g‖ *
          ⟪TensorH1ComplToTensorL2 g 0 2 (S : TensorH1Compl g 0 2),
            TensorH1ComplToTensorL2 g 0 2 (v : TensorH1Compl g 0 2)⟫_ℝ =
      ⟪(smoothFormToTensor g
        (metricHodgeLaplacianTwoForm g o α +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α) : TensorL2 0 2 g),
        TensorH1ComplToTensorL2 g 0 2 (v : TensorH1Compl g 0 2)⟫_ℝ
    rw [hj]
    simp only [map_add, map_smul, UniformSpace.Completion.coe_add,
      UniformSpace.Completion.coe_smul, inner_add_left, inner_smul_left, conj_trivial]
    linarith
  rw [twoFormCurvatureShiftedResolvent, ContinuousLinearMap.comp_apply, ← hu]
  apply Subtype.ext
  exact hj

end IndexTheory.Analysis
