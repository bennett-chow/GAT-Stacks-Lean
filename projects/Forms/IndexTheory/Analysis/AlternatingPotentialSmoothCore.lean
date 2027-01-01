import IndexTheory.Analysis.AlternatingPotentialRegularity
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Lowering

/-! # The geometric smooth-core law for alternating tensor potentials

Integration by parts for the actual rough connection Laplacian turns a smooth
rough-plus-potential identity into the actual shifted resolvent equation. The
argument works in every tensor degree without an orientation hypothesis.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem smoothTensorH1_inner_eq
    (g : SmoothRiemannianMetric I M) {s : ℕ} (T v : SmoothCcTensor g 0 s) :
    ⟪((⟨T⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s),
      ((⟨v⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s)⟫ =
    ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫ -
      ⟪(rawTensorConnLapSmooth g 0 s T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫ := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def, tensorH1Inner_def,
    ← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner,
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_covariantTensor]
  rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  rfl

variable (g : SmoothRiemannianMetric I M) (k : ℕ)
  (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
  (L : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k)
  (hL : ∀ α, rawTensorConnLapSmooth g 0 k (smoothFormToTensor g α) =
    homTensorRSFieldApply g 0 k k Q (smoothFormToTensor g α) -
      smoothFormToTensor g (L α))

include hL in
/-- The actual rough identity determines the full H¹ pairing of the smooth
operator, against arbitrary completed tensor tests. -/
theorem smoothFormPotential_tensorH1_pairing_of_rough_identity
    (α : DifferentialForm I M k) (v : TensorH1Compl g 0 k) :
    ⟪(smoothFormToTensor g (L α) : TensorL2 0 k g),
      TensorH1ComplToTensorL2 g 0 k v⟫ =
    ⟪((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 k) : TensorH1Compl g 0 k), v⟫ -
      ⟪(smoothFormToTensor g α : TensorL2 0 k g), TensorH1ComplToTensorL2 g 0 k v⟫ +
      ⟪homTensorRSFieldL2 g k k Q (smoothFormToTensor g α : TensorL2 0 k g),
        TensorH1ComplToTensorL2 g 0 k v⟫ := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_const.inner (TensorH1ComplToTensorL2 g 0 k).continuous)
      (((continuous_const.inner continuous_id).sub
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 k).continuous)).add
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 k).continuous))
  | ih S =>
    have h := smoothTensorH1_inner_eq g (smoothFormToTensor g α) S.toCcTensor
    rw [hL α, UniformSpace.Completion.coe_sub, inner_sub_left] at h
    rw [homTensorRSFieldL2_coe]
    rw [← smoothToTensorH1Compl_apply g 0 k S,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, smoothToTensorH1Compl_apply]
    linarith

include hL in
/-- The actual shifted variational resolvent inverts every smooth operator
whose rough-plus-potential identity has been established. -/
theorem alternatingPotentialResolvent_smoothForm_of_rough_identity
    (W : (tensorL2AlternatingProjection g k).range →L[ℝ]
      (tensorL2AlternatingProjection g k).range)
    (hQ : ∀ w : (tensorL2AlternatingProjection g k).range,
      homTensorRSFieldL2 g k k Q (w : TensorL2 0 k g) = (W w : TensorL2 0 k g))
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (α : DifferentialForm I M k) :
    shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
      (smoothFormToAlternatingL2 g k (L α + c • α)) =
        smoothFormToAlternatingL2 g k α := by
  let S : SmoothCcTensorH1 g 0 k := ⟨smoothFormToTensor g α⟩
  let u : (tensorH1AlternatingProjection g k).range :=
    ⟨(S : TensorH1Compl g 0 k), ⟨(S : TensorH1Compl g 0 k), by
      change tensorH1AlternatingProjection g k (S : TensorH1Compl g 0 k) =
        (S : TensorH1Compl g 0 k)
      rw [tensorH1AlternatingProjection_coe]
      apply congrArg (fun T : SmoothCcTensorH1 g 0 k => (T : TensorH1Compl g 0 k))
      apply SmoothCcTensorH1.ext
      exact (smoothAlternatingH1Projection_toCcTensor g k S).trans
        (smoothAlternatingProjection_smoothFormToTensor g k α)⟩⟩
  have hj : TensorH1ComplToTensorL2 g 0 k (S : TensorH1Compl g 0 k) =
      (smoothFormToTensor g α : TensorL2 0 k g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 k S
  have hu : u = shiftedPotentialSolution (alternatingTensorInclusion g k) W hc
      (smoothFormToAlternatingL2 g k (L α + c • α)) := by
    apply shiftedPotentialSolution_unique
    intro v
    have h := smoothFormPotential_tensorH1_pairing_of_rough_identity g k Q L hL α
      (v : TensorH1Compl g 0 k)
    change ⟪(S : TensorH1Compl g 0 k), (v : TensorH1Compl g 0 k)⟫ +
      ⟪(W (alternatingTensorInclusion g k u) : TensorL2 0 k g),
        TensorH1ComplToTensorL2 g 0 k (v : TensorH1Compl g 0 k)⟫ +
      (c - 1) * ⟪TensorH1ComplToTensorL2 g 0 k (S : TensorH1Compl g 0 k),
        TensorH1ComplToTensorL2 g 0 k (v : TensorH1Compl g 0 k)⟫ =
      ⟪(smoothFormToTensor g (L α + c • α) : TensorL2 0 k g),
        TensorH1ComplToTensorL2 g 0 k (v : TensorH1Compl g 0 k)⟫
    rw [← hQ, alternatingTensorInclusion_coe]
    change ⟪(S : TensorH1Compl g 0 k), (v : TensorH1Compl g 0 k)⟫ +
      ⟪homTensorRSFieldL2 g k k Q
        (TensorH1ComplToTensorL2 g 0 k (S : TensorH1Compl g 0 k)),
        TensorH1ComplToTensorL2 g 0 k (v : TensorH1Compl g 0 k)⟫ +
      (c - 1) * ⟪TensorH1ComplToTensorL2 g 0 k (S : TensorH1Compl g 0 k),
        TensorH1ComplToTensorL2 g 0 k (v : TensorH1Compl g 0 k)⟫ = _
    rw [hj]
    simp only [map_add, map_smul, UniformSpace.Completion.coe_add,
      UniformSpace.Completion.coe_smul, inner_add_left, inner_smul_left, conj_trivial]
    linarith
  rw [shiftedPotentialResolvent, ContinuousLinearMap.comp_apply, ← hu]
  apply Subtype.ext
  exact hj

end IndexTheory.Analysis
