/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.DyadicInterpolationSeries

/-! Homogeneity of the actual interpolation bound in mass and volume. -/
noncomputable section
open scoped ENNReal
namespace ENNReal

/-- The interpolation term has square-root energy and the correct normalized
volume homogeneity. The zero-energy case is included. -/
theorem square_mass_interpolation_homogeneity (a b x y : ℝ≥0∞)
    {q : ℝ} (hq : 2 ≤ q) :
    ((b * (x / y) ^ (1 / (2 : ℝ))) ^ (q - 2) * (a * x)) ^ (1 / q) =
      (b ^ (q - 2) * a) ^ (1 / q) * x ^ (1 / (2 : ℝ)) * y ^ (1 / q - 1 / 2) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hq2 : 0 ≤ q - 2 := sub_nonneg.mpr hq
  have hqi : 0 ≤ 1 / q := by positivity
  rw [mul_rpow_of_nonneg _ _ hq2, div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    div_rpow_of_nonneg _ _ hq2, ← rpow_mul, ← rpow_mul]
  rw [div_eq_mul_inv, ← rpow_neg]
  have he : b ^ (q - 2) * (x ^ ((1 / 2) * (q - 2)) * y ^ (-((1 / 2) * (q - 2)))) *
      (a * x) = (b ^ (q - 2) * a) *
        (x ^ ((1 / 2) * (q - 2)) * x) * y ^ (-((1 / 2) * (q - 2))) := by ring
  rw [he]
  have hx : x ^ ((1 / 2) * (q - 2)) * x = x ^ (q / 2) := by
    nth_rw 2 [← rpow_one x]
    rw [← rpow_add_of_nonneg _ _ (by positivity) (by norm_num)]
    congr 1
    ring
  rw [hx, mul_rpow_of_nonneg _ _ hqi, mul_rpow_of_nonneg _ _ hqi,
    ← rpow_mul, ← rpow_mul]
  have he1 : q / 2 * (1 / q) = 1 / 2 := by field_simp
  have he2 : -((1 / 2) * (q - 2)) * (1 / q) = 1 / q - 1 / 2 := by field_simp; ring
  rw [he1, he2]
/-- The initial average has the same normalized volume homogeneity. -/
theorem initial_mass_volume_homogeneity (c x y : ℝ≥0∞)
    (hy0 : y ≠ 0) (hyTop : y ≠ ⊤) (q : ℝ) :
    y ^ (1 / q) * (c * (x / y) ^ (1 / (2 : ℝ))) =
      c * x ^ (1 / (2 : ℝ)) * y ^ (1 / q - 1 / 2) := by
  rw [div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    rpow_sub _ _ hy0 hyTop]
  simp only [div_eq_mul_inv]
  ring

/-- Actual nonnegative real square-root coefficients agree with canonical
extended-nonnegative mass and volume factors. -/
theorem ofReal_sqrt_mass_factor {b a F V : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hF : 0 ≤ F) (hV : 0 < V) :
    ENNReal.ofReal (b * Real.sqrt (a * F / V)) =
      ENNReal.ofReal (b * Real.sqrt a) * (ENNReal.ofReal F / ENNReal.ofReal V) ^ (1 / (2 : ℝ)) := by
  rw [show a * F / V = a * (F / V) by ring, Real.sqrt_mul ha, ← mul_assoc,
    ofReal_mul (mul_nonneg hb (Real.sqrt_nonneg a)), ← ofReal_div_of_pos hV,
    ofReal_rpow_of_nonneg (div_nonneg hF hV.le) (by norm_num)]
  simp only [Real.sqrt_eq_rpow]
end ENNReal
