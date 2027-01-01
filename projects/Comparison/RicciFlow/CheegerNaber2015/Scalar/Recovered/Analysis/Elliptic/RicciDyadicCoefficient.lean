/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.DyadicInterpolationSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact dyadic scaling of the local Ricci averaging coefficients. -/
noncomputable section
open scoped ENNReal
namespace DifferentialGeometry.Analysis

/-- The radius factor in a gradient-controlled local average has exact
power homogeneity, including zero gradient energy. -/
theorem radius_sqrt_power_identity (n : ℕ) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    r * Real.sqrt (A / r ^ n) = Real.sqrt A * r ^ (1 - (n : ℝ) / 2) := by
  rw [Real.sqrt_div hA, Real.rpow_sub hr, Real.rpow_one]
  have he : Real.sqrt (r ^ n) = r ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [he]
  ring

/-- Exact growth rate of the dyadic pointwise increment coefficient. -/
theorem dyadic_radius_sqrt_power (n : ℕ) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (j : ℕ) :
    (r * (1 / (2 : ℝ)) ^ j) * Real.sqrt (A / (r * (1 / (2 : ℝ)) ^ j) ^ n) =
    (r * Real.sqrt (A / r ^ n)) * (2 ^ ((n : ℝ) / 2 - 1)) ^ j := by
  rw [radius_sqrt_power_identity n (by positivity) hA,
    radius_sqrt_power_identity n hr hA,
    Real.mul_rpow hr.le (by positivity)]
  have hp : ((1 / (2 : ℝ)) ^ j) ^ (1 - (n : ℝ) / 2) =
      (2 ^ ((n : ℝ) / 2 - 1)) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    congr 1
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  rw [hp, mul_assoc]

/-- At q=2+4/n the interpolated decay is strictly geometric in every
positive dimension; the exponent is -2/(n+2). -/
theorem ricci_dyadic_interpolation_ratio {n : ℕ} (hn : 0 < n) :
    (((2 : ℝ≥0∞) ^ ((n : ℝ) / 2 - 1)) ^ ((2 + 4 / (n : ℝ)) - 2) * (1 / 4)) ^
      (1 / (2 + 4 / (n : ℝ))) = (2 : ℝ≥0∞) ^ (-2 / ((n : ℝ) + 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [← ENNReal.rpow_mul]
  have h4 : (1 / 4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (-2 : ℝ) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_two]
    norm_num
  rw [h4, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ← ENNReal.rpow_mul]
  congr 1
  field_simp
  ring

/-- The explicit interpolation ratio is below one, including dimension two. -/
theorem ricci_dyadic_interpolation_ratio_lt_one {n : ℕ} (hn : 0 < n) :
    (((2 : ℝ≥0∞) ^ ((n : ℝ) / 2 - 1)) ^ ((2 + 4 / (n : ℝ)) - 2) * (1 / 4)) ^
      (1 / (2 + 4 / (n : ℝ))) < 1 := by
  rw [ricci_dyadic_interpolation_ratio hn]
  exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))

/-- Exact dyadic factorization of the original geometric pointwise envelope. -/
theorem ricci_dyadic_pointwise_factor (n : ℕ) (D H : ℝ) {r F V : ℝ}
    (hr : 0 < r) (hF : 0 ≤ F) (hV : 0 < V) (hH : 0 ≤ H) (j : ℕ) :
    D * (r * (1 / (2 : ℝ)) ^ j) *
      Real.sqrt ((H / (15 * (r * (1 / (2 : ℝ)) ^ j)) ^ n) * F / V) =
    (D * r * Real.sqrt ((H / (15 * r) ^ n) * F / V)) *
      (2 ^ ((n : ℝ) / 2 - 1)) ^ j := by
  have he (t : ℝ) : (H / (15 * t) ^ n) * F / V = (H * F / (15 ^ n * V)) / t ^ n := by
    rw [mul_pow]
    ring
  simp_rw [he]
  rw [mul_assoc D, dyadic_radius_sqrt_power n hr (by positivity)]
  ring

/-- Exact dyadic factorization of the quadratic mass envelope. -/
theorem ricci_dyadic_square_factor (C r : ℝ) (G : ℝ≥0∞) (j : ℕ) :
    ENNReal.ofReal (C * (r * (1 / (2 : ℝ)) ^ j) ^ 2) * G =
      (ENNReal.ofReal (C * r ^ 2) * G) * (1 / 4) ^ j := by
  have he : C * (r * (1 / (2 : ℝ)) ^ j) ^ 2 = (C * r ^ 2) * (1 / 4 : ℝ) ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
    ring
  rw [he, ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ (1 / 4) ^ j),
    ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num
  ring
end DifferentialGeometry.Analysis
