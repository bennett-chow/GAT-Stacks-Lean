/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.GaussianConvolution
import RicciFlow.Analysis.Integration.GaussianGrowthBound

/-! # Uniform distance-Gaussian mass from polynomial ball volume growth -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open RicciFlow.Analysis.Integration
namespace HeatKernel

/-- Polynomial volume growth gives a uniform mass bound at all positive times
below the horizon. The dimension and Gaussian normalization are exact. -/
theorem lintegral_metricGaussian_le_of_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (d : ℕ) {C c h T : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 < h) (hhT : h ≤ T)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ d)) :
    (∫⁻ x, ENNReal.ofReal (metricGaussian ((d : ℝ) / 2) c h p x) ∂μ) ≤
      ENNReal.ofReal (gaussianGrowthBound d C 0 c (Real.sqrt T)) := by
  have hp : (Real.sqrt h ^ d)⁻¹ = h ^ (-((d : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le, Real.rpow_neg hh.le]
    congr 2
    ring
  have hb := lintegral_scaled_gaussian_le_of_ball_growth μ p d hC (le_refl (0 : ℝ)) hc
    (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt hhT)
    (fun r hr => by simpa only [zero_mul, Real.exp_zero, mul_one] using hball r hr)
  simpa only [hp, Real.sq_sqrt hh.le, metricGaussian] using hb

/-- The same numerical bound holds in the other spatial variable, using
symmetry of the actual distance, without a second geometric assumption. -/
theorem lintegral_metricGaussian_right_le_of_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (d : ℕ) {C c h T : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 < h) (hhT : h ≤ T)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ d)) :
    (∫⁻ x, ENNReal.ofReal (metricGaussian ((d : ℝ) / 2) c h x p) ∂μ) ≤
      ENNReal.ofReal (gaussianGrowthBound d C 0 c (Real.sqrt T)) := by
  simpa only [metricGaussian, dist_comm] using
    lintegral_metricGaussian_le_of_ball_growth μ p d hC hc hh hhT hball

end HeatKernel
