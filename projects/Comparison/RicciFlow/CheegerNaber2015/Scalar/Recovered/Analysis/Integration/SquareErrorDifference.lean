/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith

/-! The actual squared difference of two approximants from their original errors. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory

/-- Two actual approximants inherit a square-mass difference bound from their
errors against the same function, without any finite-measure assumption. -/
theorem lintegral_sq_difference_le_two_errors
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f a b : X → ℝ)
    (ha : AEStronglyMeasurable (fun x => f x - a x) μ)
    (hb : AEStronglyMeasurable (fun x => f x - b x) μ) {A B : ℝ≥0∞}
    (hA : (∫⁻ x, ‖f x - a x‖ₑ ^ 2 ∂μ) ≤ A)
    (hB : (∫⁻ x, ‖f x - b x‖ₑ ^ 2 ∂μ) ≤ B) :
    (∫⁻ x, ‖a x - b x‖ₑ ^ 2 ∂μ) ≤ 2 * A + 2 * B := by
  have he (c : ℝ) : ‖c‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hpt (x : X) : ‖a x - b x‖ₑ ^ 2 ≤
      2 * ‖f x - a x‖ₑ ^ 2 + 2 * ‖f x - b x‖ₑ ^ 2 := by
    have hh : (a x - b x) ^ 2 ≤ 2 * (f x - a x) ^ 2 + 2 * (f x - b x) ^ 2 := by
      nlinarith only [sq_nonneg (2 * f x - a x - b x)]
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh'
    simpa only [he, ENNReal.ofReal_ofNat] using hh'
  calc
    _ ≤ ∫⁻ x, 2 * ‖f x - a x‖ₑ ^ 2 + 2 * ‖f x - b x‖ₑ ^ 2 ∂μ := lintegral_mono hpt
    _ = 2 * (∫⁻ x, ‖f x - a x‖ₑ ^ 2 ∂μ) + 2 * (∫⁻ x, ‖f x - b x‖ₑ ^ 2 ∂μ) := by
      rw [lintegral_add_left' ((ha.enorm.pow_const 2).const_mul 2),
        lintegral_const_mul'' _ (ha.enorm.pow_const 2),
        lintegral_const_mul'' _ (hb.enorm.pow_const 2)]
    _ ≤ 2 * A + 2 * B := add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB)
end MeasureTheory
