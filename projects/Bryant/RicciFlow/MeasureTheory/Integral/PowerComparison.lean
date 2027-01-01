/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# From density powers to logarithmic weights

For positive densities, a power comparison is equivalent to a comparison
weighted by their logarithmic potentials. The normalization constants are
kept explicit, including when a weight exponent is negative.
-/

namespace Real

/-- The density weighted by its logarithmic potential, in exponential form. -/
theorem exp_mul_neg_log_sub_mul {k : ℝ} (hk : 0 < k) (α B : ℝ) :
    exp (α * (-log k - B)) * k = exp ((1 - α) * log k - α * B) := by
  calc
    _ = exp (α * (-log k - B)) * exp (log k) := by rw [exp_log hk]
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- A power comparison gives the weighted density comparison with its exact
normalization factor. The exponent relation is explicit. -/
theorem exp_mul_neg_log_sub_mul_le_of_power_le
    {k₀ k₁ C l α₀ α₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hC : 0 < C)
    (hα₁ : α₁ ≤ 1) (hl : l * (1 - α₁) = 1 - α₀)
    (hk : k₁ ≤ C * k₀ ^ l) (B₀ B₁ : ℝ) :
    exp (α₁ * (-log k₁ - B₁)) * k₁ ≤
      (C ^ (1 - α₁) * exp (α₀ * B₀ - α₁ * B₁)) *
        (exp (α₀ * (-log k₀ - B₀)) * k₀) := by
  have hlog : log k₁ ≤ log C + l * log k₀ := by
    have h := log_le_log hk₁ hk
    rwa [log_mul hC.ne' (rpow_pos_of_pos hk₀ _).ne', log_rpow hk₀] at h
  rw [exp_mul_neg_log_sub_mul hk₁, exp_mul_neg_log_sub_mul hk₀,
    rpow_def_of_pos hC, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hα₁)
  have he : (1 - α₁) * (log C + l * log k₀) - α₁ * B₁ =
      (log C * (1 - α₁) + (α₀ * B₀ - α₁ * B₁)) +
        ((1 - α₀) * log k₀ - α₀ * B₀) := by
    rw [mul_add, ← mul_assoc, mul_comm (1 - α₁) l, hl]
    ring
  exact (sub_le_sub_right h _).trans_eq he

end Real

namespace MeasureTheory

/-- Pointwise domination of positive densities with exponential weights
implies domination of the actual weighted measures. -/
theorem withDensity_exp_le_of_density_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {k₀ k₁ f₀ f₁ : X → ℝ} {C α₀ α₁ : ℝ}
    (hk₀ : Measurable k₀) (hk₁ : Measurable k₁)
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hk₀₀ : ∀ x, 0 ≤ k₀ x) (hk₁₀ : ∀ x, 0 ≤ k₁ x) (hC : 0 ≤ C)
    (hle : ∀ x, Real.exp (α₁ * f₁ x) * k₁ x ≤
      C * (Real.exp (α₀ * f₀ x) * k₀ x)) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (k₁ x))).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (α₁ * f₁ x))) ≤
      ENNReal.ofReal C • (μ.withDensity (fun x ↦ ENNReal.ofReal (k₀ x))).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (α₀ * f₀ x))) := by
  have he₀ : Measurable (fun x ↦ Real.exp (α₀ * f₀ x)) :=
    Real.continuous_exp.measurable.comp (hf₀.const_mul α₀)
  have he₁ : Measurable (fun x ↦ Real.exp (α₁ * f₁ x)) :=
    Real.continuous_exp.measurable.comp (hf₁.const_mul α₁)
  rw [← withDensity_mul μ hk₁.ennreal_ofReal he₁.ennreal_ofReal,
    ← withDensity_mul μ hk₀.ennreal_ofReal he₀.ennreal_ofReal,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [] with x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (hk₁₀ x), ← ENNReal.ofReal_mul (hk₀₀ x),
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_comm (k₁ x), mul_comm (k₀ x)] using hle x

end MeasureTheory
