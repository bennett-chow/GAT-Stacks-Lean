/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.L2Stability
import Mathlib.Probability.Moments.Variance

/-! # Mean absolute fluctuation of a square

A small variance of a scalar observable controls the mean absolute
fluctuation of its square, using only its second moment.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-- Centering at the mean loses at most a factor two compared with
centering at any prescribed real constant. -/
theorem integral_abs_sub_mean_le_two_integral_abs_sub_const
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (c : ℝ) :
    (∫ x, |f x - ∫ y, f y ∂μ| ∂μ) ≤ 2 * ∫ x, |f x - c| ∂μ := by
  let m := ∫ y, f y ∂μ
  have hmean : |c - m| ≤ ∫ x, |f x - c| ∂μ := by
    have hh := abs_integral_le_integral_abs (f := fun x => f x - c) (μ := μ)
    rw [integral_sub hf (integrable_const c)] at hh
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, abs_sub_comm] using hh
  calc
    _ ≤ ∫ x, |f x - c| + |c - m| ∂μ := by
      apply integral_mono (hf.sub (integrable_const m)).abs
        ((hf.sub (integrable_const c)).abs.add (integrable_const _))
      intro x
      exact abs_sub_le _ _ _
    _ = (∫ x, |f x - c| ∂μ) + |c - m| := by
      erw [integral_add (hf.sub (integrable_const c)).abs (integrable_const _)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Pi.sub_apply]
    _ ≤ _ := by linarith only [hmean]

/-- On a probability space, the square fluctuation is bounded by four
times the product of the root variance and the L2 norm. No fourth moment
or sign condition on the observable is required. -/
theorem integral_abs_sq_sub_mean_le_four_sqrt_variance
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, |f x ^ 2 - ∫ y, f y ^ 2 ∂μ| ∂μ) ≤
      4 * Real.sqrt (variance f μ) * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  let m := ∫ x, f x ∂μ
  have hm : MemLp (fun _ : X => m) 2 μ := memLp_const m
  have hmean : |m| ≤ lpNorm f 2 μ := by
    simpa only [integral_zero, sub_zero] using
      abs_integral_sub_le_lpNorm_two hf (memLp_const (0 : ℝ))
  have hc : lpNorm (fun _ : X => m) 2 μ = |m| := by
    simp [lpNorm_const' (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num), Real.norm_eq_abs]
  have hnorm : lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    rw [← lpNorm_two_sq_eq_integral_sq hf.aestronglyMeasurable, Real.sqrt_sq lpNorm_nonneg]
  have hvar : lpNorm (fun x => f x - m) 2 μ = Real.sqrt (variance f μ) := by
    rw [variance_eq_integral hf.aemeasurable]
    change lpNorm (fun x => f x - m) 2 μ = Real.sqrt (∫ x, (f x - m) ^ 2 ∂μ)
    rw [← lpNorm_two_sq_eq_integral_sq (f := fun x => f x - m) (hf.sub hm).aestronglyMeasurable,
      Real.sqrt_sq lpNorm_nonneg]
  have hs := integral_abs_sq_sub_sq_le hf hm
  rw [hc, hvar] at hs
  have hh := integral_abs_sub_mean_le_two_integral_abs_sub_const hf.integrable_sq (m ^ 2)
  calc
    _ ≤ 2 * ∫ x, |f x ^ 2 - m ^ 2| ∂μ := hh
    _ ≤ 2 * (Real.sqrt (variance f μ) * (lpNorm f 2 μ + |m|)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ 4 * Real.sqrt (variance f μ) * lpNorm f 2 μ := by
      nlinarith only [mul_le_mul_of_nonneg_left hmean (Real.sqrt_nonneg (variance f μ))]
    _ = _ := by rw [hnorm]

end MeasureTheory
