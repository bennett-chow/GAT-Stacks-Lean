/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarTensor
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarGradientEnergy
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2

/-! Actual scalar gradients have the metric L2 norm of their tensor differentials. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact smooth scalar gradients have finite metric Lp norm on a possibly
noncompact manifold. -/
theorem memLp_metric_grad_of_compactSupport (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (p : ℝ≥0∞) : MemLp (fun x => Real.sqrt
      (g.inner x (gradFun g f x) (gradFun g f x))) p (riemannianVolumeMeasure I M g) := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let V := gradG g ⟨f, hf⟩
  have hVcs : HasCompactSupport V := hasCompactSupport_grad_g g ⟨f, hf⟩ hc
  have hnormcs : HasCompactSupport (fun x => Real.sqrt (g.inner x (V x) (V x))) := by
    apply hVcs.mono'
    intro x hx
    by_contra hn
    have hz : V x = 0 := by
      by_contra hnz
      exact hn (subset_tsupport V hnz)
    exact hx (by dsimp only; rw [hz, map_zero, Real.sqrt_zero])
  exact (Real.continuous_sqrt.comp
    (TangentBundle.continuous_g_inner_of_smooth_sections g V V)).memLp_of_hasCompactSupport
      hnormcs

/-- Equality of the actual metric-gradient L2 norm and the tensor derivative norm. -/
theorem scalar_grad_eLpNorm_eq_covGrad_norm [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) :
    eLpNorm (fun x => Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 S.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toSection) x))) 2
        (riemannianVolumeMeasure I M g) = ENNReal.ofReal ‖covGrad g 0 0 S‖ := by
  let f := TensorRSField.scalar0 S.toSection
  let N := fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))
  have hmem : MemLp N 2 (riemannianVolumeMeasure I M g) :=
    memLp_metric_grad_of_compactSupport g (TensorRSField.scalar0_smooth S.toSection)
      (SmoothCcTensor.hasCompactSupport_scalar0 g S) 2
  have hsq : ‖hmem.toLp N‖ ^ 2 = ‖covGrad g 0 0 S‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, scalar_covGrad_norm_sq_energy_noncompact]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hmem] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g f x))
  have heq := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [Lp.norm_toLp] at heq
  change eLpNorm N 2 _ = _
  rw [← heq, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]

/-- Metric differences of actual gradients are controlled by the canonical H1
completion distance. -/
theorem scalar_grad_sub_eLpNorm_le_h1_norm [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensorH1 g 0 0) :
    eLpNorm (fun x => Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x -
        gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x -
        gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x))) 2
        (riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal ‖smoothToTensorH1Compl g 0 0 S - smoothToTensorH1Compl g 0 0 T‖ := by
  have hgrad (x : M) :
      gradFun g (TensorRSField.scalar0 (S - T).toCcTensor.toSection) x =
        gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x -
          gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x := by
    rw [SmoothCcTensorH1.toCcTensor_sub, SmoothCcTensor.toSection_sub,
      TensorRSField.scalar0_sub]
    exact Geometry.Connection.gradFun_sub g
      ((TensorRSField.scalar0_smooth S.toCcTensor.toSection).mdifferentiable (by simp) x)
      ((TensorRSField.scalar0_smooth T.toCcTensor.toSection).mdifferentiable (by simp) x)
  have heq := scalar_grad_eLpNorm_eq_covGrad_norm g (S - T).toCcTensor
  simp_rw [hgrad] at heq
  rw [heq, ← map_sub]
  apply ENNReal.ofReal_le_ofReal
  have hn := tensorCovGradL2Compl_apply_norm_le g 0 0 (smoothToTensorH1Compl g 0 0 (S - T))
  rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe] at hn
  exact hn

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
