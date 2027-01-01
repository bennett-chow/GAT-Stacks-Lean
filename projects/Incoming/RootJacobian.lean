/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted computation of the real Jacobian factor.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # The positive root in the adapted measure -/

namespace MMPCheck

/-- An ℓ-fold complex Jacobian in the coefficient is an ordinary real
Jacobian in the volume density, for every positive Cartier index. -/
theorem root_jacobian (u J a : ℂ) {ℓ : ℕ} (hℓ : 0 < ℓ) {s : ℝ} (hs : 0 < s) (C : ℝ) :
    C * (‖u * J ^ ℓ‖ ^ 2 / s) ^ (1 / (ℓ : ℝ)) * ‖a‖ ^ 2 =
      C * (‖u * (J * a) ^ ℓ‖ ^ 2 / s) ^ (1 / (ℓ : ℝ)) := by
  have h : ‖u * (J * a) ^ ℓ‖ ^ 2 / s = ‖u * J ^ ℓ‖ ^ 2 / s * (‖a‖ ^ 2) ^ ℓ := by
    rw [mul_pow J a, ← mul_assoc, norm_mul, mul_pow, norm_pow, pow_right_comm]
    ring
  rw [h, Real.mul_rpow (div_nonneg (sq_nonneg _) hs.le) (pow_nonneg (sq_nonneg _) _),
    one_div, Real.pow_rpow_inv_natCast (sq_nonneg _) hℓ.ne', mul_assoc]

end MMPCheck
