/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Davies.OneVolumeAlgebra

/-! # Uniform one-volume Gaussian coefficient -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- Relative volume growth is absorbed into a Gaussian with a uniform
coefficient for every radius at most R. The original positive volumes are retained. -/
theorem one_volume_gaussian_algebra (n : ℕ) {a d r R Λ C k V W : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : 0 < r) (hrR : r ≤ R)
    (hΛ : 0 < Λ) (hC : 0 ≤ C) (hV : 0 < V) (hW : 0 < W)
    (hvol : V ≤ Real.exp (a * (d + 2 * r)) * (2 * (d + 2 * r) / r) ^ n * W)
    (hk : k ≤ C / Real.sqrt (V * W) * Real.exp (-(d ^ 2) / (8 * Λ * r ^ 2))) :
    k ≤ (C * (4 : ℝ) ^ n * Real.exp (2 * a * R + 4 * Λ * ((n : ℝ) + a * R) ^ 2)) / V *
      Real.exp (-(d ^ 2) / (16 * Λ * r ^ 2)) := by
  let z := d / r
  let L := (n : ℝ) + a * R
  let F₀ := (4 : ℝ) ^ n * Real.exp (2 * a * R)
  let F := F₀ * Real.exp (L * z)
  have hR : 0 < R := hr.trans_le hrR
  have hz : 0 ≤ z := div_nonneg hd hr.le
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hF₀ : 1 ≤ F₀ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) (Real.one_le_exp_iff.mpr (by positivity))
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le hF₀
    (Real.one_le_exp_iff.mpr (mul_nonneg hL hz))
  have hcost : Real.exp (a * (d + 2 * r)) * (2 * (d + 2 * r) / r) ^ n ≤ F := by
    apply (cross_center_coefficient_bound n hd hr).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hrR (by positivity : 0 ≤ 2 * a))) (by positivity)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hrR ha) _) hz
    · exact (Real.exp_pos _).le
    · exact zero_le_one.trans hF₀
  have hratio : V ≤ F * W := hvol.trans (mul_le_mul_of_nonneg_right hcost hW.le)
  have hinv := inverse_sqrt_one_volume hV hW hF hratio
  have hcoef : C / Real.sqrt (V * W) ≤ C * F / V := by
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using mul_le_mul_of_nonneg_left hinv hC
  have hexp8 : -(d ^ 2) / (8 * Λ * r ^ 2) = -(z ^ 2) / (8 * Λ) := by
    dsimp only [z]
    field_simp
  have hexp16 : -(d ^ 2) / (16 * Λ * r ^ 2) = -(z ^ 2) / (16 * Λ) := by
    dsimp only [z]
    field_simp
  have hpre := hk.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
  rw [hexp8] at hpre
  have habs := mul_le_mul_of_nonneg_left (linear_gaussian_absorption (L := L) (z := z) hΛ)
    (by positivity : 0 ≤ C * F₀ / V)
  calc
    k ≤ C * F / V * Real.exp (-(z ^ 2) / (8 * Λ)) := hpre
    _ = (C * F₀ / V) * (Real.exp (L * z) * Real.exp (-(z ^ 2) / (8 * Λ))) := by
      dsimp only [F]
      ring
    _ ≤ (C * F₀ / V) * (Real.exp (4 * Λ * L ^ 2) *
        Real.exp (-(z ^ 2) / (16 * Λ))) := habs
    _ = _ := by
      rw [hexp16, Real.exp_add]
      dsimp only [F₀, L]
      ring

end RicciFlow.Analysis.Parabolic
