/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.SpecialFunctions.GaussianQuadratic
import RicciFlow.MeasureTheory.Integral.RealDensity
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Exact quadratic exponential moments of Gaussian measures -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal


namespace ProbabilityTheory

private theorem standardGaussian_density :
    gaussianReal 0 1 = volume.withDensity (fun x =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1
  funext x
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 3
  ring

private theorem integral_exp_quadratic_standardGaussian_aux {a : ℝ} (ha : 2 * a < 1) (b d : ℝ) :
    (∫ x, Real.exp (a * x ^ 2 + b * x + d) ∂gaussianReal 0 1) =
      (Real.sqrt (1 - 2 * a))⁻¹ * Real.exp (d + b ^ 2 / (2 * (1 - 2 * a))) := by
  rw [standardGaussian_density, integral_withDensity_ofReal (by fun_prop)
    (Eventually.of_forall (fun x => by positivity))]
  have he (x : ℝ) :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
        Real.exp (a * x ^ 2 + b * x + d) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / 2 - a) * x ^ 2 + b * x + d) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, Real.integral_exp_neg_mul_sq_add_mul (by linarith : 0 < 1 / 2 - a)]
  have hden : 4 * (1 / 2 - a) = 2 * (1 - 2 * a) := by ring
  rw [hden]
  have hroot : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 2 - a)) =
      (Real.sqrt (1 - 2 * a))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp
  rw [← mul_assoc, hroot]


end ProbabilityTheory

namespace ProbabilityTheory

private theorem gaussianReal_map_standard_affine (m : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => Real.sqrt v * z + m) = gaussianReal m v := by
  rw [show (fun z => Real.sqrt v * z + m) =
    (fun x => x + m) ∘ (fun z => Real.sqrt v * z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  apply NNReal.eq
  exact Real.sq_sqrt v.coe_nonneg

private theorem gaussian_quadratic_affine (a b d m z : ℝ) (v : ℝ≥0) :
    a * (Real.sqrt v * z + m) ^ 2 + b * (Real.sqrt v * z + m) + d =
      (a * v) * z ^ 2 + (Real.sqrt v * (2 * a * m + b)) * z +
        (a * m ^ 2 + b * m + d) := by
  linear_combination a * z ^ 2 * Real.sq_sqrt v.coe_nonneg

private theorem gaussian_quadratic_exponent {a : ℝ} {v : ℝ≥0}
    (hav : 2 * a * v < 1) (b d m : ℝ) :
    a * m ^ 2 + b * m + d + (Real.sqrt v * (2 * a * m + b)) ^ 2 /
        (2 * (1 - 2 * (a * v))) =
      d + (a * m ^ 2 + b * m + v * b ^ 2 / 2) / (1 - 2 * a * v) := by
  have hd : 1 - 2 * a * v ≠ 0 := by linarith
  rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
  have he : 1 - 2 * (a * (v : ℝ)) = 1 - 2 * a * v := by ring
  rw [he]
  generalize hD : 1 - 2 * a * v = D at hd ⊢
  field_simp
  rw [← hD]
  ring

/-- Exact quadratic exponential integral under a Gaussian with arbitrary mean and variance.
Zero variance is included; only the strictly positive quadratic denominator is required. -/
theorem integral_exp_quadratic_gaussianReal (m : ℝ) (v : ℝ≥0) {a : ℝ}
    (hav : 2 * a * v < 1) (b d : ℝ) :
    (∫ x, Real.exp (a * x ^ 2 + b * x + d) ∂gaussianReal m v) =
      (Real.sqrt (1 - 2 * a * v))⁻¹ *
        Real.exp (d + (a * m ^ 2 + b * m + v * b ^ 2 / 2) / (1 - 2 * a * v)) := by
  rw [← gaussianReal_map_standard_affine m v, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [gaussian_quadratic_affine]
  rw [integral_exp_quadratic_standardGaussian_aux (by nlinarith : 2 * (a * (v : ℝ)) < 1),
    gaussian_quadratic_exponent hav]
  congr 3
  ring

/-- Quadratic exponential integrability under a Gaussian, including zero variance. -/
theorem integrable_exp_quadratic_gaussianReal (m : ℝ) (v : ℝ≥0) {a : ℝ}
    (hav : 2 * a * v < 1) (b d : ℝ) :
    Integrable (fun x => Real.exp (a * x ^ 2 + b * x + d)) (gaussianReal m v) := by
  by_contra hi
  have h := integral_exp_quadratic_gaussianReal m v hav b d
  rw [integral_undef hi] at h
  have hp : 0 < (Real.sqrt (1 - 2 * a * v))⁻¹ *
      Real.exp (d + (a * m ^ 2 + b * m + v * b ^ 2 / 2) / (1 - 2 * a * v)) := by positivity
  linarith

end ProbabilityTheory

namespace ProbabilityTheory

/-- Standard Gaussian specialization of the quadratic integral formula. -/
theorem integral_exp_quadratic_standardGaussian {a : ℝ} (ha : 2 * a < 1) (b d : ℝ) :
    (∫ x, Real.exp (a * x ^ 2 + b * x + d) ∂gaussianReal 0 1) =
      (Real.sqrt (1 - 2 * a))⁻¹ * Real.exp (d + b ^ 2 / (2 * (1 - 2 * a))) := by
  have h := integral_exp_quadratic_gaussianReal 0 1 (by simpa using ha) b d
  simpa only [NNReal.coe_one, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
    zero_add, one_mul, div_div, mul_comm (1 - 2 * a) 2] using h

/-- Integrability of a quadratic exponential under the standard Gaussian below the threshold. -/
theorem integrable_exp_quadratic_standardGaussian {a : ℝ} (ha : 2 * a < 1) (b d : ℝ) :
    Integrable (fun x => Real.exp (a * x ^ 2 + b * x + d)) (gaussianReal 0 1) :=
  integrable_exp_quadratic_gaussianReal 0 1 (by simpa using ha) b d

end ProbabilityTheory
