/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Rescaling the cutoff Bernstein estimate

The cutoff on a potential band of width comparable to the parabolic scale
has first and second derivative errors of orders `1/r` and `1/r²`. The
calculation below makes the resulting constant independent of that width. -/

namespace BryantLaw
/-- Dimensionless upper bound for the coefficient multiplying the undifferentiated tensor. -/
def bandCoefficient (D P : ℝ) := 3*P + 4*D + 36*D^2 + 1

/-- Uniform gain of one power of the squared inverse length scale. -/
theorem bernstein_scale_bound {q r D P₀ P₁ U : ℝ} (hq : 0 < q) (h₁ : q ≤ 1)
    (hr : 0 < r) (hD : 0 ≤ D) (hp₀ : 0 ≤ P₀) (hp₁ : 0 ≤ P₁) (hU : 0 ≤ U)
    (hcut : r⁻¹ ≤ D * q) :
    let A := (3*P₁*q + (4/r + 4/r^2) + 2*(16/r^2) + q)/2
    let a := bandCoefficient D P₁
    2*(A*U + (P₁*q*(U*q) + A*(4*P₀*q*U))/q) ≤
      2*(a+P₁+4*a*P₀)*(U*q) := by
  let A := (3*P₁*q + (4/r + 4/r^2) + 2*(16/r^2) + q)/2
  let a := bandCoefficient D P₁
  have hsq : r⁻¹^2 ≤ D^2*q := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hcut 2
    rw [mul_pow] at h
    have ht : q^2 ≤ q := by nlinarith only [mul_nonneg hq.le (sub_nonneg.mpr h₁)]
    exact h.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg D))
  have hA : A ≤ a*q := by
    dsimp only [A,a,bandCoefficient]
    simp only [div_eq_mul_inv,← inv_pow]
    nlinarith only [hcut,hsq,hq.le,mul_nonneg hp₁ hq.le,mul_nonneg hD hq.le,
      mul_nonneg (sq_nonneg D) hq.le]
  change 2*(A*U + (P₁*q*(U*q) + A*(4*P₀*q*U))/q) ≤ _
  have hprod := mul_le_mul_of_nonneg_right hA (show 0 ≤ 4*P₀*q*U by positivity)
  calc
    _ ≤ 2*((a*q)*U + (P₁*q*(U*q) + (a*q)*(4*P₀*q*U))/q) := by
      gcongr
    _ = 2*(a+P₁+4*a*P₀)*(U*q) := by field_simp; ring

end BryantLaw
