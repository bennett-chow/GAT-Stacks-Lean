import Continuation.SignatureTensorH1.Completion
import Continuation.SignatureTensorL2.DenseEmbedding

/-! Density, contraction and faithfulness for the original tensor H1 construction. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.L2
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth tensors are dense for the original H1 energy completion. -/
theorem denseRange_smoothToTensorH1Compl (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (smoothToTensorH1Compl g r s) :=
  UniformSpace.Completion.denseRange_coe

/-- The original continuous extension of the smooth H1-to-L2 map is a contraction. -/
theorem TensorH1ComplToTensorL2_norm_le (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorH1Compl g r s) : ‖TensorH1ComplToTensorL2 g r s u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le ((TensorH1ComplToTensorL2 g r s).continuous.norm) continuous_norm
  | ih S =>
    rw [← smoothToTensorH1Compl_apply, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
      smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact SmoothCcTensorH1.l2Norm_le_h1Norm S

/-- The original H1-to-L2 map has dense range because it contains every smooth tensor. -/
theorem TensorH1ComplToTensorL2_denseRange (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (TensorH1ComplToTensorL2 g r s) := by
  apply (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g r s)).mono
  rintro _ ⟨S, rfl⟩
  exact ⟨smoothToTensorH1Compl g r s ⟨S⟩,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g r s ⟨S⟩⟩

/-- The actual smooth tensor is recoverable from its H1 completion image. -/
theorem smoothToTensorH1Compl_injective (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Function.Injective (smoothToTensorH1Compl g r s) := by
  intro S T h
  apply SmoothCcTensorH1.ext
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  have hh := congrArg (TensorH1ComplToTensorL2 g r s) h
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe] at hh
  exact hh

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
