/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Real quadratic exponential integration -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace Real

private theorem exp_quadratic_complete_square {q : ℝ} (hq : 0 < q) (r d x : ℝ) :
    exp (-q * x ^ 2 + r * x + d) =
      exp (-q * (x - r / (2 * q)) ^ 2) * exp (d + r ^ 2 / (4 * q)) := by
  rw [← exp_add]
  congr 1
  field_simp
  ring

/-- Real Gaussian square-completion formula with a strictly positive decay coefficient. -/
theorem integral_exp_neg_mul_sq_add_mul {q : ℝ} (hq : 0 < q) (r d : ℝ) :
    (∫ x : ℝ, exp (-q * x ^ 2 + r * x + d)) =
      sqrt (Real.pi / q) * exp (d + r ^ 2 / (4 * q)) := by
  simp_rw [exp_quadratic_complete_square hq]
  rw [integral_mul_const,
    integral_sub_right_eq_self (fun x : ℝ => exp (-q * x ^ 2)), integral_gaussian]

/-- A real quadratic exponential with strictly negative leading coefficient is integrable. -/
theorem integrable_exp_neg_mul_sq_add_mul {q : ℝ} (hq : 0 < q) (r d : ℝ) :
    Integrable (fun x : ℝ => exp (-q * x ^ 2 + r * x + d)) := by
  by_contra hi
  have h := integral_exp_neg_mul_sq_add_mul hq r d
  rw [integral_undef hi] at h
  have hp : 0 < sqrt (Real.pi / q) * exp (d + r ^ 2 / (4 * q)) := by positivity
  linarith

end Real
