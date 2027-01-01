/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.GaussianAbsorption

/-! The quantitative Gaussian gain on a curvature-scale annulus. -/

noncomputable section

namespace RicciFlow.Analysis

/-- The annulus δ⁻¹/2 ≤ d ≤ 5δ⁻¹/2 gives uniform polynomial and exponential
bounds in the single variable δ²t. The constants are numerical. -/
theorem annular_entropy_gaussian_bound {δ t d P : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hP : 0 ≤ P) (hd₀ : δ⁻¹ / 2 ≤ d) (hd₁ : d ≤ 5 / 2 * δ⁻¹) :
    (P + 2 * d ^ 2 / t) * Real.exp (-(d ^ 2 / (6 * t))) ≤
      (P + 18 / (δ ^ 2 * t)) * Real.exp (-1 / (24 * (δ ^ 2 * t))) := by
  have hz₀ : 1 / 2 ≤ δ * d := by
    calc
      (1 / 2 : ℝ) = δ * (δ⁻¹ / 2) := by field_simp
      _ ≤ δ * d := mul_le_mul_of_nonneg_left hd₀ hδ.le
  have hz₁ : δ * d ≤ 5 / 2 := by
    calc
      δ * d ≤ δ * (5 / 2 * δ⁻¹) := mul_le_mul_of_nonneg_left hd₁ hδ.le
      _ = 5 / 2 := by field_simp
  have hzsq₀ : 1 / 4 ≤ (δ * d) ^ 2 := by nlinarith
  have hzsq₁ : (δ * d) ^ 2 ≤ 9 := by nlinarith
  have hfrac : 2 * d ^ 2 / t ≤ 18 / (δ ^ 2 * t) := by
    apply (div_le_div_iff₀ ht (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hzsq₁ ht.le
    nlinarith
  have hexp : Real.exp (-(d ^ 2 / (6 * t))) ≤
      Real.exp (-1 / (24 * (δ ^ 2 * t))) := by
    apply Real.exp_le_exp.mpr
    have hh : 1 / (24 * (δ ^ 2 * t)) ≤ d ^ 2 / (6 * t) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hmul := mul_le_mul_of_nonneg_right hzsq₀ ht.le
      nlinarith
    simpa only [neg_div] using neg_le_neg hh
  exact mul_le_mul (add_le_add le_rfl hfrac) hexp (Real.exp_pos _).le (by positivity)

end RicciFlow.Analysis
