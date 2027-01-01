/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The isotropic Gaussian on the Euclidean product plane

The product of two centered real Gaussian measures with common variance v
is canonically the standard Euclidean Gaussian scaled by sqrt(v). This
includes zero variance and uses the established WithLp 2 product norm.
-/

noncomputable section
open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal
namespace ProbabilityTheory
/-- Two independent centered real Gaussians are the isotropic Gaussian plane. -/
theorem map_prod_gaussianReal_eq_map_stdGaussian (v : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (toLp 2) =
      (stdGaussian (WithLp 2 (ℝ × ℝ))).map (fun z => Real.sqrt (v : ℝ) • z) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add, charFun_map_smul, charFun_stdGaussian]
  congr 1
  simp only [← Complex.ofReal_pow]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt v.coe_nonneg, prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_sub]
  change -(↑(v : ℝ) * (↑t.ofLp.1 : ℂ) ^ 2 / 2) -
    ↑(v : ℝ) * (↑t.ofLp.2 : ℂ) ^ 2 / 2 =
    -(↑(v : ℝ) * ((↑t.ofLp.1 : ℂ) ^ 2 + (↑t.ofLp.2 : ℂ) ^ 2)) / 2
  ring
end ProbabilityTheory

