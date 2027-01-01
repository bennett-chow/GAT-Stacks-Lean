/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.H1H2Composition
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2

/-! Norm decomposition in the existing canonical noncompact tensor H1 space. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The completed canonical H1 norm splits into the actual L2 component and
covariant-gradient L2 component, without global compactness. -/
theorem tensorH1Compl_norm_sq_components_noncompact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorH1Compl g r s) :
    ‖u‖ ^ 2 = ‖TensorH1ComplToTensorL2 g r s u‖ ^ 2 +
      ‖tensorCovGradL2Compl g r s u‖ ^ 2 := by
  refine isClosed_property UniformSpace.Completion.denseRange_coe
    (isClosed_eq (continuous_norm.pow 2)
      (((TensorH1ComplToTensorL2 g r s).continuous.norm.pow 2).add
        ((tensorCovGradL2Compl g r s).continuous.norm.pow 2))) ?_ u
  intro S
  change ‖(S : UniformSpace.Completion (SmoothCcTensorH1 g r s))‖ ^ 2 =
    ‖TensorH1ComplToTensorL2 g r s (smoothToTensorH1Compl g r s S)‖ ^ 2 +
      ‖tensorCovGradL2Compl g r s (smoothToTensorH1Compl g r s S)‖ ^ 2
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe]
  simp only [UniformSpace.Completion.norm_coe]
  exact DifferentialGeometry.Analysis.Spectral.smooth_cc_tensor_h1_norm_sq_eq_covariant_jet
    g r s S.toCcTensor
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
