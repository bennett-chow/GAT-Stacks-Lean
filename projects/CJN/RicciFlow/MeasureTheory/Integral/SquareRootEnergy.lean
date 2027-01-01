/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Square-root energy bounds with the actual measure mass.
No finiteness or integrability assumption is needed for the extended integrals. -/

open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory

/-- The square of the integral of a nonnegative function is bounded by
its squared integral times the mass, including infinite values. -/
theorem sq_lintegral_le_mass_mul_lintegral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  norm_num only [Pi.mul_apply, ENNReal.rpow_two, one_pow, lintegral_one, mul_one] at h
  have hc (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [mul_pow, hc, mul_comm] using pow_le_pow_left' h 2

/-- A quadratic energy bound gives a linear bound on the integral of its
square root, with the same measure and no integrability assumptions. -/
theorem lintegral_ofReal_sqrt_le_mul_mass
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEMeasurable f μ) {a : ℝ} (ha : 0 ≤ a)
    (he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (a ^ 2) * μ univ) :
    (∫⁻ x, ENNReal.ofReal (Real.sqrt (f x)) ∂μ) ≤ ENNReal.ofReal a * μ univ := by
  have hm := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp_aemeasurable hf
  have h := sq_lintegral_le_mass_mul_lintegral_sq hm
  have hs (x : X) : ENNReal.ofReal (Real.sqrt (f x)) ^ 2 = ENNReal.ofReal (f x) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    by_cases hx : 0 ≤ f x
    · rw [Real.sq_sqrt hx]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx), zero_pow (by norm_num),
        ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]
  simp only [Function.comp_def] at h
  simp_rw [hs] at h
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
  apply h.trans
  calc
    μ univ * (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ μ univ * (ENNReal.ofReal (a ^ 2) * μ univ) :=
      mul_le_mul' le_rfl he
    _ = (ENNReal.ofReal a * μ univ) ^ 2 := by rw [ENNReal.ofReal_pow ha]; ring

end MeasureTheory
