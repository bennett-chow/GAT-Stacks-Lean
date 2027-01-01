/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-!
# Absolute error from a squared error on a probability space

An elementary quadratic majorant suffices, without a measurability assumption
on the error. Extended nonnegative integrals avoid totalized Bochner integrals.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- A strict squared-error bound on a probability space implies the corresponding
strict absolute-error bound. -/
theorem lintegral_ofReal_abs_lt_of_sq_lt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) < ENNReal.ofReal (ε ^ 2)) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂μ) < ENNReal.ofReal ε := by
  have hmajor : ∀ x, |f x| ≤ (f x ^ 2 + ε ^ 2) / (2 * ε) := by
    intro x
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (|f x| - ε), sq_abs (f x)]
  have hden0 : ENNReal.ofReal (2 * ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hinvfin := ENNReal.inv_ne_top.mpr hden0
  have hinv0 := ENNReal.inv_ne_zero.mpr (ENNReal.ofReal_ne_top (r := 2 * ε))
  calc
    (∫⁻ x, ENNReal.ofReal |f x| ∂μ) ≤
        ∫⁻ x, (ENNReal.ofReal (f x ^ 2) + ENNReal.ofReal (ε ^ 2)) *
          (ENNReal.ofReal (2 * ε))⁻¹ ∂μ := by
      apply lintegral_mono
      intro x
      convert ENNReal.ofReal_le_ofReal (hmajor x) using 1
      rw [ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp only [div_eq_mul_inv]
    _ = ((∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) + ENNReal.ofReal (ε ^ 2)) *
        (ENNReal.ofReal (2 * ε))⁻¹ := by
      rw [lintegral_mul_const' _ _ hinvfin,
        lintegral_add_right _ measurable_const]
      simp
    _ < (ENNReal.ofReal (ε ^ 2) + ENNReal.ofReal (ε ^ 2)) *
        (ENNReal.ofReal (2 * ε))⁻¹ := by
      rw [mul_comm _ ((ENNReal.ofReal (2 * ε))⁻¹), mul_comm _ ((ENNReal.ofReal (2 * ε))⁻¹)]
      apply ENNReal.mul_lt_mul_right hinv0 hinvfin
      exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top h
    _ = ENNReal.ofReal ε := by
      rw [← div_eq_mul_inv, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_div_of_pos
        (by positivity : 0 < 2 * ε)]
      congr 1
      field_simp
      ring

end MeasureTheory
