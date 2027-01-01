/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianEnergy
import RicciFlow.Geometry.Measure.BochnerRicciEnergy
import DifferentialGeometry.Geometry.Metric.Evaluation

/-!
# Scalar and Bochner flux energies from the actual Hessian

Finite Hessian energy supplies the actual Laplacian and squared-gradient
derivative energies. These produce the Bochner flux energy with an explicit
dimensional bound. All integrability conclusions hold for any Borel measure.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.Geometry.Metric
variable [MeasurableSpace M] [BorelSpace M]
/-- Finite intrinsic Hessian energy gives finite actual Laplacian energy with the trace bound. -/
theorem integrable_laplacian_sq_of_hessian_energy
    (g : SmoothRiemannianMetric I M) (X : C^∞⟮I, M; ℝ⟯) (μ : Measure M)
    (hH : Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) μ) :
    Integrable (fun x => (ΔG g X x) ^ 2) μ ∧
    (∫ x, (ΔG g X x) ^ 2 ∂μ) ≤ (Module.finrank ℝ E : ℝ) *
      (∫ x, normSq0S g x 2
        (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂μ) := by
  have hd := hH.const_mul (Module.finrank ℝ E : ℝ)
  have hi : Integrable (fun x => (ΔG g X x) ^ 2) μ := by
    apply hd.mono' ((Δ_g_contMDiff g X).pow 2).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ΔG g X x))]
        using laplacian_sq_le_dim_mul_hessian_normSq g X x
  refine ⟨hi, ?_⟩
  have hb := integral_mono hi hd (laplacian_sq_le_dim_mul_hessian_normSq g X)
  rwa [integral_const_mul] at hb

/-- Bounded gradient and finite Hessian energy control the gradient of squared gradient norm. -/
theorem integrable_normGradSq_gradient_energy_of_hessian_energy
    (g : SmoothRiemannianMetric I M) (X : C^∞⟮I, M; ℝ⟯) (μ : Measure M)
    {A : ℝ} (hX : ∀ x, g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2)
    (hH : Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) μ) :
    Integrable (fun x => g.inner x (gradientFun g (normGradSqFun g X) x)
      (gradientFun g (normGradSqFun g X) x)) μ ∧
    (∫ x, g.inner x (gradientFun g (normGradSqFun g X) x)
      (gradientFun g (normGradSqFun g X) x) ∂μ) ≤
    4 * A ^ 2 * (∫ x, normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂μ) := by
  let u : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g X, normGradSqFun_contMDiff g X.contMDiff⟩
  have hd := hH.const_mul (4 * A ^ 2)
  have hs := (contMDiff_metric_inner g (gradG g u) (gradG g u)).continuous
  have hm : AEStronglyMeasurable (fun x =>
      g.inner x (gradientFun g (normGradSqFun g X) x)
        (gradientFun g (normGradSqFun g X) x)) μ := hs.measurable.aestronglyMeasurable
  have hi : Integrable (fun x => g.inner x (gradientFun g (normGradSqFun g X) x)
      (gradientFun g (normGradSqFun g X) x)) μ := by
    apply hd.mono' hm
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x
        (gradientFun g (normGradSqFun g X) x))]
        using normGradSq_gradient_energy_le_hessian_normSq g X x (hX x)
  refine ⟨hi, ?_⟩
  have hb := integral_mono hi hd
    (fun x => normGradSq_gradient_energy_le_hessian_normSq g X x (hX x))
  rwa [integral_const_mul] at hb
end DifferentialGeometry.Geometry.Operator

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.Geometry.Metric
variable [MeasurableSpace M] [BorelSpace M]
/-- Bounded profile and gradient produce finite Bochner flux energy from Hessian energy alone. -/
theorem integrable_bochnerRicciFlux_energy_of_hessian_energy
    (g : SmoothRiemannianMetric I M) (w X : C^∞⟮I, M; ℝ⟯) (μ : Measure M)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hX : ∀ x, g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2)
    (hH : Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) μ) :
    Integrable (fun x => g.inner x (bochnerRicciFlux g w X x)
      (bochnerRicciFlux g w X x)) μ ∧
    (∫ x, g.inner x (bochnerRicciFlux g w X x) (bochnerRicciFlux g w X x) ∂μ) ≤
      2 * W ^ 2 * A ^ 2 * (1 + (Module.finrank ℝ E : ℝ)) *
        (∫ x, normSq0S g x 2
          (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂μ) := by
  have hu := integrable_normGradSq_gradient_energy_of_hessian_energy g X μ hX hH
  have hl := integrable_laplacian_sq_of_hessian_energy g X μ hH
  have hF := integrable_bochnerRicciFlux_energy g w X μ hw hX hu.1 hl.1
  refine ⟨hF.1, hF.2.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hu.2
    (div_nonneg (sq_nonneg W) (by norm_num : (0 : ℝ) ≤ 2))
  have h2 := mul_le_mul_of_nonneg_left hl.2
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg W)) (sq_nonneg A))
  calc
    _ ≤ W ^ 2 / 2 *
        (4 * A ^ 2 * (∫ x, normSq0S g x 2
          (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂μ)) +
        2 * W ^ 2 * A ^ 2 *
        ((Module.finrank ℝ E : ℝ) * (∫ x, normSq0S g x 2
          (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂μ)) :=
      add_le_add h1 h2
    _ = _ := by ring
end DifferentialGeometry.Geometry.Operator

