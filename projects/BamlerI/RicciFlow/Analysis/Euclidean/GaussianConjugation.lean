/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Exact pointwise identities for a quadratic Gaussian conjugation -/
set_option autoImplicit false
noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace
namespace RicciFlow.Analysis.Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The conjugated square cancels its exponential density exactly, including zero. -/
theorem exp_weighted_sq (z q : ℝ) :
    Real.exp (-2 * q) * (z * Real.exp q) ^ 2 = z ^ 2 := by
  have he : Real.exp (-2 * q) * Real.exp q ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [mul_pow]
  nlinarith [he]

/-- The entropy under the same density has the exact quadratic potential term.
The zero test value is handled using the actual convention for log zero. -/
theorem exp_weighted_sq_log (z q : ℝ) :
    Real.exp (-2 * q) * ((z * Real.exp q) ^ 2 * Real.log ((z * Real.exp q) ^ 2)) =
      z ^ 2 * Real.log (z ^ 2) + 2 * q * z ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  have hlog : Real.log ((z * Real.exp q) ^ 2) = Real.log (z ^ 2) + 2 * q := by
    rw [mul_pow, Real.log_mul (pow_ne_zero 2 hz) (pow_ne_zero 2 (Real.exp_ne_zero q)),
      Real.log_pow]
    simp [Real.log_pow]
  rw [← mul_assoc, exp_weighted_sq, hlog]
  ring

/-- Actual gradient of a test multiplied by the exponential of a quadratic
potential. The two scalar parameters are arbitrary. -/
theorem gradient_mul_exp_quadratic {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (a b : ℝ) :
    gradient (fun y => f y * Real.exp (a + b * ‖y‖ ^ 2)) x =
      Real.exp (a + b * ‖x‖ ^ 2) • (gradient f x + (2 * b * f x) • x) := by
  have hq := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul b).const_add a).exp
  have hd := hf.hasFDerivAt.mul hq
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient]
  change fderiv ℝ (f * (fun y => Real.exp (a + b * ‖y‖ ^ 2))) x = _
  rw [hd.fderiv]
  ext y
  simp [map_smul, map_add, innerSL_apply_apply]
  ring

/-- Exact weighted Dirichlet density after quadratic conjugation. This exposes
the mixed term as the actual differential applied to the position vector. -/
theorem exp_weighted_gradient_sq {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (a b : ℝ) :
    Real.exp (-2 * (a + b * ‖x‖ ^ 2)) *
      ‖gradient (fun y => f y * Real.exp (a + b * ‖y‖ ^ 2)) x‖ ^ 2 =
        ‖gradient f x‖ ^ 2 + 4 * b * f x * fderiv ℝ f x x +
          4 * b ^ 2 * ‖x‖ ^ 2 * f x ^ 2 := by
  rw [gradient_mul_exp_quadratic hf]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [mul_comm (Real.exp (a + b * ‖x‖ ^ 2))
    ‖gradient f x + (2 * b * f x) • x‖, exp_weighted_sq]
  rw [norm_add_sq_real]
  simp only [inner_smul_right, inner_gradient_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

end RicciFlow.Analysis.Euclidean
