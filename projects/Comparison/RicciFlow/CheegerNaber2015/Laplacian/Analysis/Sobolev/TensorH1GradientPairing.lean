/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1WeakGradient

/-! The canonical H1 derivative pairing is the actual weak-gradient pairing. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.TensorMetric DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The bilinear scalar tensor energy is the actual metric gradient pairing. -/
theorem scalar_covGrad_inner_eq_gradient_pairing
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 0) :
    ⟪covGrad g 0 0 S, covGrad g 0 0 T⟫_ℝ =
      ∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toSection) x)
        (gradFun g (TensorRSField.scalar0 T.toSection) x)
        ∂riemannianVolumeMeasure I M g := by
  rw [SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
    tensorInnerPointwise_eq_inner0S, scalar_covGrad_eq_differential_noncompact,
    scalar_covGrad_eq_differential_noncompact,
    Geometry.Curvature.inner0S_differential1FormFun_pair_eq_grad_inner]
  rfl

/-- Integration by parts extends from compact smooth sections to the canonical
H1 completion, without finite total volume. -/
theorem tensorH1_derivative_pairing_integration_by_parts
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    (T : SmoothCcTensorH1 g 0 0) :
    ⟪tensorCovGradL2Compl g 0 0 u,
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ =
      -(∫ x, tensorH1ScalarLpNoncompact g u x *
        divergenceG g (gradG g ⟨TensorRSField.scalar0 T.toCcTensor.toSection,
          TensorRSField.scalar0_smooth T.toCcTensor.toSection⟩) x
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let X := gradG g ⟨TensorRSField.scalar0 T.toCcTensor.toSection,
    TensorRSField.scalar0_smooth T.toCcTensor.toSection⟩
  have hX : HasCompactSupport X := hasCompactSupport_grad_g g _
    (SmoothCcTensor.hasCompactSupport_scalar0 g T.toCcTensor)
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hdiv : MemLp (divergenceG g X) 2 μ :=
    (divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hX)
  let F := hdiv.toLp (divergenceG g X)
  have hident (w : TensorH1Compl g 0 0) :
      ⟪F, tensorH1ScalarLpNoncompact g w⟫_ℝ =
        ∫ x, tensorH1ScalarLpNoncompact g w x * divergenceG g X x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hdiv] with x hx
    rw [show F x = divergenceG g X x from hx]
    rfl
  have heq : ∀ w : TensorH1Compl g 0 0,
      ⟪tensorCovGradL2Compl g 0 0 w,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ =
        -⟪F, tensorH1ScalarLpNoncompact g w⟫_ℝ := by
    apply isClosed_property (denseRange_smoothToTensorH1Compl g 0 0)
      (isClosed_eq ((tensorCovGradL2Compl g 0 0).continuous.inner continuous_const)
        (continuous_const.inner (tensorH1ScalarLpNoncompact g).continuous).neg)
    intro S
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      UniformSpace.Completion.inner_coe, scalar_covGrad_inner_eq_gradient_pairing]
    have hs := hasWeakRiemannianGradLp_of_smooth
      (Analysis.Sobolev.Intrinsic.hasWeakRiemannianGrad_grad_g_of_contMDiff g
        (TensorRSField.scalar0_smooth S.toCcTensor.toSection))
    have hp := hs.pairing_eq X hX
    change (∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (X x) ∂μ) = -(∫ x, TensorRSField.scalar0 S.toCcTensor.toSection x *
        divergenceG g X x ∂μ) at hp
    change (∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (X x) ∂μ) = -⟪F, tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S)⟫_ℝ
    rw [hp, hident]
    congr 1
    apply integral_congr_ae
    have ha : (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S) : M → ℝ)
        =ᵐ[μ] TensorRSField.scalar0 S.toCcTensor.toSection := by
      rw [tensorH1ScalarLpNoncompact_smooth]
      exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2)
    filter_upwards [ha] with x hx
    rw [hx]
  exact (heq u).trans (congrArg Neg.neg (hident u))

/-- Any actual weak gradient of the scalar representative realizes the
canonical derivative pairing against compact smooth tests. -/
theorem tensorH1_derivative_pairing_eq_weak_gradient
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G)
    (T : SmoothCcTensorH1 g 0 0) :
    ⟪tensorCovGradL2Compl g 0 0 u,
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ =
      ∫ x, g.inner x (G x) (gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x)
        ∂riemannianVolumeMeasure I M g := by
  rw [tensorH1_derivative_pairing_integration_by_parts]
  exact (hG.pairing_eq
    (gradG g ⟨TensorRSField.scalar0 T.toCcTensor.toSection,
      TensorRSField.scalar0_smooth T.toCcTensor.toSection⟩)
    (hasCompactSupport_grad_g g _
      (SmoothCcTensor.hasCompactSupport_scalar0 g T.toCcTensor))).symm
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
