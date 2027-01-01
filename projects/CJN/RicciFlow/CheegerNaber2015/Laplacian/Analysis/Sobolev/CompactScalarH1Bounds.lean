/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothContraction
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.ScalarGradientLp

/-! Normal contractions on the full noncompact scalar tensor H1 completion. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual scalar and metric-gradient L2 domination gives a uniform bound in
the noncompact scalar H1 completion. -/
theorem smooth_scalar_h1_norm_le_of_domination [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 0 0)
    {Hf : M → ℝ} (hH : MemLp Hf 2 (riemannianVolumeMeasure I M g))
    (hs : ∀ x, |TensorRSField.scalar0 S.toCcTensor.toSection x| ≤ Hf x)
    (hd : ∀ x, Real.sqrt (g.inner x
      (Geometry.Operator.gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (Geometry.Operator.gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)) ≤ Hf x) :
    ‖smoothToTensorH1Compl g 0 0 S‖ ≤ 2 * ‖hH.toLp Hf‖ := by
  let U := smoothToTensorH1Compl g 0 0 S
  have hsLp : ‖tensorH1ScalarLpNoncompact g U‖ ≤ ‖hH.toLp Hf‖ := by
    rw [tensorH1ScalarLpNoncompact_smooth, Lp.norm_toLp, Lp.norm_toLp]
    apply ENNReal.toReal_mono hH.eLpNorm_ne_top
    exact eLpNorm_mono_ae_real (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).aestronglyMeasurable
      (Eventually.of_forall hs)
  have hdLp : ‖tensorCovGradL2Compl g 0 0 U‖ ≤ ‖hH.toLp Hf‖ := by
    change ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)‖ ≤ _
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe,
      Lp.norm_toLp]
    have hle := eLpNorm_mono_ae_real (p := 2)
      (memLp_metric_grad_of_compactSupport g (TensorRSField.scalar0_smooth S.toCcTensor.toSection)
        (SmoothCcTensor.hasCompactSupport_scalar0 g S.toCcTensor) 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hd x)
    rw [scalar_grad_eLpNorm_eq_covGrad_norm] at hle
    have hbound := ENNReal.toReal_mono hH.eLpNorm_ne_top hle
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hbound
  have hnorm := tensorH1_scalar_derivative_norm_sq g U
  have h1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hsLp
  have h2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hdLp
  nlinarith [norm_nonneg U, norm_nonneg (hH.toLp Hf)]
end DifferentialGeometry
