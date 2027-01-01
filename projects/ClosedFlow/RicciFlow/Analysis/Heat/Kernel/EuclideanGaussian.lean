/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp

/-!
# Identification of canonical Euclidean heat-kernel and Gaussian measures

This is the existing pinned explicit Euclidean kernel, not a new
general evolving-kernel existence construction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ContDiff

namespace ProbabilityTheory

/-- The existing canonical Euclidean kernel at gap one half is the variance-one Gaussian. -/
theorem euclidean_heatKernel_half_eq_gaussianPDFReal (m z : ℝ) :
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel (1/2) (z-m) =
      gaussianPDFReal m 1 z := by
  simp only [DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel,
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatScale,
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat,
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeatMass,
    Module.finrank_self, Nat.cast_one, pow_one, smul_eq_mul, Real.norm_eq_abs,
    sq_abs, gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [Real.rpow_div_two_eq_sqrt 1 (by positivity), Real.rpow_one]
  have he : -(4:ℝ)⁻¹ * ((Real.sqrt (1/2))⁻¹*(z-m))^2 = -(z-m)^2/2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [he, ← mul_assoc, ← mul_inv_rev]
  congr 2
  rw [← Real.sqrt_mul (by positivity : (0:ℝ)≤Real.pi / (4:ℝ)⁻¹)]
  congr 1
  ring

/-- Equality of actual Gaussian and Euclidean heat-kernel measures. -/
theorem gaussianReal_eq_euclidean_heatKernel_half_measure (m : ℝ) :
    gaussianReal m 1 = volume.withDensity (fun z => ENNReal.ofReal
      (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel (1/2) (z-m))) := by
  rw [gaussianReal_of_var_ne_zero m one_ne_zero]
  congr 1
  funext z
  rw [euclidean_heatKernel_half_eq_gaussianPDFReal]
  rfl

end ProbabilityTheory
