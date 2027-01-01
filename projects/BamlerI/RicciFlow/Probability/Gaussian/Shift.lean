/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.QuadraticIntegral

/-!
# Actual shifted Gaussian likelihood and all real power moments
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ContDiff

namespace ProbabilityTheory

/-- The actual likelihood of a translated standard normal distribution. -/
theorem gaussianReal_withDensity_shift (a : ℝ) :
    (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (Real.exp (a*z-a^2/2))) =
      gaussianReal a 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    gaussianReal_of_var_ne_zero a one_ne_zero, ← withDensity_mul]
  · congr 1
    funext z
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one,
      sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  · exact measurable_gaussianPDF _ _
  · fun_prop

/-- All real likelihood moments for a translated standard Gaussian. -/
theorem integral_gaussian_shift_likelihood_rpow (a q : ℝ) :
    (∫ z, (Real.exp (a*z-a^2/2))^q ∂gaussianReal 0 1) =
      Real.exp (a^2/2*q*(q-1)) := by
  simp_rw [← Real.exp_mul]
  have he (z : ℝ) : (a*z-a^2/2)*q = (0:ℝ)*z^2+(a*q)*z+(-a^2/2*q) := by ring
  simp_rw [he]
  rw [integral_exp_quadratic_standardGaussian (by norm_num)]
  norm_num
  ring

/-- Genuine integrability of every real likelihood power. -/
theorem integrable_gaussian_shift_likelihood_rpow (a q : ℝ) :
    Integrable (fun z => (Real.exp (a*z-a^2/2))^q) (gaussianReal 0 1) := by
  simp_rw [← Real.exp_mul]
  have he : (fun z : ℝ => Real.exp ((a*z-a^2/2)*q)) =
      (fun z => Real.exp ((0:ℝ)*z^2+(a*q)*z+(-a^2/2*q))) := by
    funext z; congr 1; ring
  rw [he]
  exact integrable_exp_quadratic_standardGaussian (by norm_num) _ _

/-- The likelihood formula as an actual Radon--Nikodym derivative. -/
theorem rnDeriv_gaussianReal_shift (a : ℝ) :
    (gaussianReal a 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun z => ENNReal.ofReal (Real.exp (a*z-a^2/2)) := by
  rw [← gaussianReal_withDensity_shift a]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

end ProbabilityTheory
