/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.ConditionalMean

/-!
# Variance control of a weighted mean

A measurable weight in `[0,1]` has variance at most `m * (1-m)`, where `m`
is its actual mean. Covariance Cauchy–Schwarz therefore bounds the change
in mean under arbitrary fractional reweighting. The quotient theorem requires
positive mean weight, includes mean one, and requires no event representation.

This module supplies the measure-theoretic step in the common-mass entropy
comparison of the Bamler blueprint. It does not assert that comparison or
any geometric heat-kernel estimate.
-/

open MeasureTheory
open scoped ENNReal
namespace ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measurable weight in [0,1] has variance at most m(1-m), where m is its actual mean. -/
theorem variance_le_mean_mul_one_sub_mean_of_unit_weight
    {w : X → ℝ} (hw : AEStronglyMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw1 : ∀ᵐ x ∂μ, w x ≤ 1) :
    variance w μ ≤ (∫ x, w x ∂μ) * (1 - ∫ x, w x ∂μ) := by
  have hw2 : MemLp w 2 μ := MemLp.of_bound hw 1 (by
    filter_upwards [hw0, hw1] with x h0 h1
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1)
  rw [variance_eq_sub hw2]
  simp only [Pi.pow_apply]
  have hsq : (∫ x, (w x) ^ 2 ∂μ) ≤ ∫ x, w x ∂μ := by
    apply integral_mono_ae (hw2.integrable_sq) (hw2.integrable (by norm_num))
    filter_upwards [hw0, hw1] with x h0 h1
    nlinarith
  nlinarith

/-- Reweighting by a nonzero actual unit-interval weight changes the mean by a
variance bound, with no event or indicator assumption. -/
theorem abs_integral_mul_div_sub_integral_le_sqrt_variance
    {f w : X → ℝ} (hf : MemLp f 2 μ) (hw : AEStronglyMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw1 : ∀ᵐ x ∂μ, w x ≤ 1)
    (hm : 0 < ∫ x, w x ∂μ) :
    |(∫ x, f x * w x ∂μ) / (∫ x, w x ∂μ) - ∫ x, f x ∂μ| ≤
      Real.sqrt ((1 - ∫ x, w x ∂μ) / (∫ x, w x ∂μ) * variance f μ) := by
  have hw2 : MemLp w 2 μ := MemLp.of_bound hw 1 (by
    filter_upwards [hw0, hw1] with x h0 h1
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1)
  have hv := variance_le_mean_mul_one_sub_mean_of_unit_weight hw hw0 hw1
  have hvf := variance_nonneg f μ
  have hbound : ((∫ x, f x * w x ∂μ) - (∫ x, w x ∂μ) * (∫ x, f x ∂μ)) ^ 2 ≤
      (∫ x, w x ∂μ) * (1 - ∫ x, w x ∂μ) * variance f μ := by
    calc
      _ = covariance f w μ ^ 2 := by
        rw [covariance_eq_sub hf hw2]
        simp only [Pi.mul_apply]
        ring
      _ ≤ variance f μ * variance w μ := covariance_sq_le_variance_mul_variance hf hw2
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv hvf]
  apply Real.abs_le_sqrt
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
  have hm0 : (∫ x, w x ∂μ) ≠ 0 := ne_of_gt hm
  calc
    ((∫ x, f x * w x ∂μ) / (∫ x, w x ∂μ) - ∫ x, f x ∂μ) ^ 2 *
        (∫ x, w x ∂μ) ^ 2 =
      ((∫ x, f x * w x ∂μ) - (∫ x, w x ∂μ) * (∫ x, f x ∂μ)) ^ 2 := by field_simp
    _ ≤ _ := hbound
    _ = _ := by field_simp

end ProbabilityTheory
