/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarTensorLp
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl

/-! Scalar L2 and forcing maps on the canonical noncompact H1 completion. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual scalar L2 class of a canonical H1 completion element. -/
def tensorH1ScalarLpNoncompact (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (tensorScalarToLpNoncompact g).comp (TensorH1ComplToTensorL2 g 0 0)

/-- On compact smooth sections the map is the actual scalar representative. -/
theorem tensorH1ScalarLpNoncompact_smooth
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 0 0) :
    tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S) =
      (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).toLp
        (TensorRSField.scalar0 S.toCcTensor.toSection) := by
  change tensorScalarToLpNoncompact g
    (TensorH1ComplToTensorL2 g 0 0 (smoothToTensorH1Compl g 0 0 S)) = _
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  exact tensorScalarToLpNoncompact_toL2 g S.toCcTensor

/-- The scalar L2 norm is bounded by the canonical H1 norm without compactness. -/
theorem tensorH1ScalarLpNoncompact_norm_le
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0) :
    ‖tensorH1ScalarLpNoncompact g u‖ ≤ ‖u‖ := by
  refine isClosed_property UniformSpace.Completion.denseRange_coe
    (isClosed_le (tensorH1ScalarLpNoncompact g).continuous.norm continuous_norm) ?_ u
  intro S
  change ‖tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S)‖ ≤
    ‖(S : UniformSpace.Completion (SmoothCcTensorH1 g 0 0))‖
  rw [tensorH1ScalarLpNoncompact_smooth, UniformSpace.Completion.norm_coe, Lp.norm_toLp]
  rw [← SmoothCcTensor.norm_eq_scalar0_eLpNorm]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

/-- Actual L2 forcing gives a bounded linear functional on the canonical H1 space. -/
def tensorH1ScalarForcingNoncompact (g : SmoothRiemannianMetric I M)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : TensorH1Compl g 0 0 →L[ℝ] ℝ :=
  (innerSL ℝ F).comp (tensorH1ScalarLpNoncompact g)

/-- The forcing bound is quantitative in the actual scalar L2 norm. -/
theorem tensorH1ScalarForcingNoncompact_bound
    (g : SmoothRiemannianMetric I M) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (u : TensorH1Compl g 0 0) :
    |tensorH1ScalarForcingNoncompact g F u| ≤ ‖F‖ * ‖u‖ := by
  change |⟪F, tensorH1ScalarLpNoncompact g u⟫_ℝ| ≤ _
  exact (abs_real_inner_le_norm F _).trans
    (mul_le_mul_of_nonneg_left (tensorH1ScalarLpNoncompact_norm_le g u) (norm_nonneg F))
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
