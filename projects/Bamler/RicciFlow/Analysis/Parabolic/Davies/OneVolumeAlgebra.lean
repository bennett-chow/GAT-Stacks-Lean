/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Explicit absorption for one-volume Gaussian bounds -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- The actual coarse relative-volume coefficient has only exponential growth
in distance divided by the ball radius. -/
theorem cross_center_coefficient_bound (n : ℕ) {a d r : ℝ}
    (hd : 0 ≤ d) (hr : 0 < r) :
    Real.exp (a * (d + 2 * r)) * (2 * (d + 2 * r) / r) ^ n ≤
      (4 : ℝ) ^ n * Real.exp (2 * a * r) * Real.exp (((n : ℝ) + a * r) * (d / r)) := by
  have hz : 0 ≤ d / r := div_nonneg hd hr.le
  have hbase : 2 * (d + 2 * r) / r ≤ 4 * Real.exp (d / r) := by
    have he := Real.add_one_le_exp (d / r)
    have hid : 2 * (d + 2 * r) / r = 2 * (d / r + 2) := by field_simp
    rw [hid]
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (d + 2 * r) / r) hbase n
  have hh := mul_le_mul_of_nonneg_left hp (Real.exp_pos (a * (d + 2 * r))).le
  rw [mul_pow, ← Real.exp_nat_mul] at hh
  have he : Real.exp (a * (d + 2 * r)) * Real.exp ((n : ℝ) * (d / r)) =
      Real.exp (2 * a * r) * Real.exp (((n : ℝ) + a * r) * (d / r)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc
    _ ≤ Real.exp (a * (d + 2 * r)) * ((4 : ℝ) ^ n * Real.exp ((n : ℝ) * (d / r))) := hh
    _ = (4 : ℝ) ^ n * (Real.exp (a * (d + 2 * r)) * Real.exp ((n : ℝ) * (d / r))) := by ring
    _ = _ := by rw [he]; ring

/-- A linear distance cost is absorbed by halving the Gaussian decay rate. -/
theorem linear_gaussian_absorption {L z Λ : ℝ} (hΛ : 0 < Λ) :
    Real.exp (L * z) * Real.exp (-(z ^ 2) / (8 * Λ)) ≤
      Real.exp (4 * Λ * L ^ 2) * Real.exp (-(z ^ 2) / (16 * Λ)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hid : (4 * Λ * L ^ 2 + -(z ^ 2) / (16 * Λ)) -
      (L * z + -(z ^ 2) / (8 * Λ)) = (z - 8 * Λ * L) ^ 2 / (16 * Λ) := by
    field_simp
    ring
  have hh : 0 ≤ (4 * Λ * L ^ 2 + -(z ^ 2) / (16 * Λ)) -
      (L * z + -(z ^ 2) / (8 * Λ)) := by
    rw [hid]
    positivity
  linarith

/-- An actual relative-volume bound converts the two-volume denominator to
one volume. The coarse factor is allowed to be larger than its square root. -/
theorem inverse_sqrt_one_volume {V W C : ℝ} (hV : 0 < V) (hW : 0 < W)
    (hC : 1 ≤ C) (hratio : V ≤ C * W) :
    1 / Real.sqrt (V * W) ≤ C / V := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hbig : V ^ 2 ≤ C ^ 2 * (V * W) := by
    have hVW : 0 ≤ V * W := mul_nonneg hV.le hW.le
    have h1 := mul_le_mul_of_nonneg_left hratio hV.le
    have h2 : C ≤ C ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hVW
    nlinarith
  have hs := Real.sqrt_le_sqrt hbig
  rw [Real.sqrt_sq hV.le, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0] at hs
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hV hW)) hV).mpr
  simpa only [one_mul] using hs

end RicciFlow.Analysis.Parabolic
