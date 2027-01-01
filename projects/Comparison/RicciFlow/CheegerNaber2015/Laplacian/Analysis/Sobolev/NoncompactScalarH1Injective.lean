/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1GradientPairing
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothContraction

/-! Faithfulness of the actual scalar representative on noncompact tensor H1. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual zero scalar representative forces the completed H1 element to
vanish, by compact-test integration by parts and density. -/
theorem tensorH1ScalarLpNoncompact_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (tensorH1ScalarLpNoncompact g) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  let D := tensorCovGradL2Compl g 0 0
  have htest (T : SmoothCcTensorH1 g 0 0) :
      ⟪D u, D (smoothToTensorH1Compl g 0 0 T)⟫_ℝ = 0 := by
    rw [tensorH1_derivative_pairing_integration_by_parts, hu]
    have hzero : (fun x => (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x *
        Integral.DivergenceTheorem.divergenceG g (Geometry.Operator.gradG g
          ⟨Tensor0SBundle.TensorRSField.scalar0 T.toCcTensor.toSection,
            Tensor0SBundle.TensorRSField.scalar0_smooth T.toCcTensor.toSection⟩) x)
        =ᵐ[riemannianVolumeMeasure I M g] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx
      simp only [hx, zero_mul, Pi.zero_apply]
    rw [integral_congr_ae hzero]
    simp only [Pi.zero_apply, integral_zero, neg_zero]
  have hall : ∀ v : TensorH1Compl g 0 0, ⟪D u, D v⟫_ℝ = 0 := by
    apply isClosed_property (denseRange_smoothToTensorH1Compl g 0 0)
      (isClosed_eq (continuous_const.inner D.continuous) continuous_const)
    exact htest
  have hnormD : ‖D u‖ ^ 2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using hall u
  have hnorm := tensorH1_scalar_derivative_norm_sq g u
  rw [hu, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hnorm
  have hz : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact norm_eq_zero.mp hz
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
