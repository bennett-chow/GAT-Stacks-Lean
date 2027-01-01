/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted scalar Young inequalities

These estimates separate principal energy, source energy, and a zeroth-order
error. They apply to actual nonnegative densities without geometric assumptions.
-/
namespace Real
private theorem sqrt_product_eighth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ a / 8 + 2 * b := by
  nlinarith [sq_nonneg (Real.sqrt a - 4 * Real.sqrt b),
    Real.sq_sqrt ha, Real.sq_sqrt hb]
private theorem sqrt_product_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ a + b := by
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
    Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private theorem sqrt_add_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Young absorption for a weighted first-order operator error. -/
theorem weighted_error_absorption {e o p r t K A B n w G : ℝ}
    (he0 : 0 ≤ e) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : 0 ≤ n) (hw : 0 ≤ w) (hG : 0 ≤ G)
    (he : e ≤ K * t ^ 2 * r) (hp : p ≤ n * G)
    (ho : o ≤ w ^ 2 * (A * G + B * t ^ 2 * r)) :
    Real.sqrt e * Real.sqrt o + Real.sqrt p * (w * Real.sqrt e) ≤
      w * G / 4 + (2 * K * (A + n) + K + B) * t ^ 2 * w * r := by
  have hO : Real.sqrt o ≤ w * (Real.sqrt (A * G) + Real.sqrt (B * t ^ 2 * r)) := by
    calc
      _ ≤ Real.sqrt (w ^ 2 * (A * G + B * t ^ 2 * r)) := Real.sqrt_le_sqrt ho
      _ = w * Real.sqrt (A * G + B * t ^ 2 * r) := by
        rw [Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq_eq_abs, abs_of_nonneg hw]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_add_bound (mul_nonneg hA hG)
        (by positivity)) hw
  have hP : Real.sqrt p ≤ Real.sqrt n * Real.sqrt G :=
    (Real.sqrt_le_sqrt hp).trans_eq (Real.sqrt_mul hn G)
  have hAE := sqrt_product_eighth hG (mul_nonneg hA he0)
  have hnE := sqrt_product_eighth hG (mul_nonneg hn he0)
  rw [Real.sqrt_mul hA e] at hAE
  rw [Real.sqrt_mul hn e] at hnE
  have hBE := sqrt_product_sum he0 (show 0 ≤ B * t ^ 2 * r by positivity)
  have h₁ : Real.sqrt e * Real.sqrt o ≤ w * (G / 8 + 2 * A * e + e + B * t ^ 2 * r) := by
    have h := mul_le_mul_of_nonneg_left hO (Real.sqrt_nonneg e)
    have h' := add_le_add hAE hBE
    have h'' := mul_le_mul_of_nonneg_left h' hw
    rw [Real.sqrt_mul hA G] at h
    nlinarith
  have h₂ : Real.sqrt p * (w * Real.sqrt e) ≤ w * (G / 8 + 2 * n * e) := by
    have h := mul_le_mul_of_nonneg_right hP (mul_nonneg hw (Real.sqrt_nonneg e))
    have h' := mul_le_mul_of_nonneg_left hnE hw
    nlinarith
  have hc : 0 ≤ w * (2 * A + 2 * n + 1) := by positivity
  have he' := mul_le_mul_of_nonneg_left he hc
  nlinarith
/-- Young absorption for a weighted first-order source pairing. -/
theorem weighted_source_absorption {F o w r t A B G : ℝ}
    (hF : 0 ≤ F) (hw : 0 ≤ w) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (ho : o ≤ w ^ 2 * (A * G + B * t ^ 2 * r)) :
    Real.sqrt F * Real.sqrt o ≤ w * G / 8 + (2 * A + 1) * w * F + B * t ^ 2 * w * r := by
  have hb : Real.sqrt o ≤ w * (Real.sqrt (A * G) + Real.sqrt (B * t ^ 2 * r)) := by
    calc
      _ ≤ Real.sqrt (w ^ 2 * (A * G + B * t ^ 2 * r)) := Real.sqrt_le_sqrt ho
      _ = w * Real.sqrt (A * G + B * t ^ 2 * r) := by
        rw [Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq_eq_abs, abs_of_nonneg hw]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sqrt_add_bound (mul_nonneg hA hG) (by positivity)) hw
  have hy := sqrt_product_eighth hG (mul_nonneg hA hF)
  rw [Real.sqrt_mul hA F] at hy
  have hz := sqrt_product_sum hF (show 0 ≤ B * t ^ 2 * r by positivity)
  have hh := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg F)
  rw [Real.sqrt_mul hA G] at hh
  have hy' := mul_le_mul_of_nonneg_left hy hw
  have hz' := mul_le_mul_of_nonneg_left hz hw
  nlinarith

end Real
