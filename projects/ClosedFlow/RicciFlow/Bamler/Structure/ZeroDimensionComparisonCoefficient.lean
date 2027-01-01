/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PrintedComparisonCoefficient
import RicciFlow.Bamler.Structure.SharpWeightedComparisonCoefficient

/-! # The original comparison coefficients in dimension zero

The actual weighted Dirac measures have mass one. These bounds preserve the
existing numerical functions, using a retained Gaussian annular term and the
literal rank-zero normalization. No replacement by a capped coefficient is used.
-/
set_option autoImplicit false
noncomputable section
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
namespace RicciFlow.Bamler.Structure

private theorem gaussian_one_le {l c b A : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hc : 0 < c) (hA : 0 ≤ A) :
    1 ≤ Real.gaussianAnnularConstant l c b A := by
  have hq : 0 < l / (1 - l) := div_pos hl0 (sub_pos.mpr hl1)
  have hs := Real.summable_gaussian_annular_residual hq hc b A
  have hterm := hs.le_tsum 1 (fun _ _ => Real.exp_nonneg _)
  simp only [Nat.cast_one, mul_one, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero] at hterm
  exact (Real.one_le_exp (add_nonneg (mul_nonneg hq.le (sq_nonneg _)) hA)).trans
    (hterm.trans (Real.tsum_gaussian_annular_residual_le hl0 hl1 hc b A))

private theorem center_one_le (n : ℕ) {l c D A : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hc : 0 < c) (hA : 0 ≤ A) :
    1 ≤ centerGaussianConstant n l c D A := by
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (div_nonneg (Hn_pos n).le (by norm_num)))
    (gaussian_one_le hl0 hl1 hc hA)

private theorem profile_nonneg (n : ℕ) (R : ℝ) :
    0 ≤ kernelProfileLogFactor n 1 R := by
  simp only [kernelProfileLogFactor, mul_one, Real.one_rpow, Real.log_one, sub_zero]
  exact add_nonneg zero_le_one (Real.log_nonneg (one_lt_logGradientKernelBound n R).le)

private theorem power_one_le (n : ℕ) {l R Y D L0 L1 : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hY : 0 ≤ Y) :
    1 ≤ kernelPowerComparisonConstant n l R Y D L0 L1 := by
  unfold kernelPowerComparisonConstant
  apply one_le_mul_of_one_le_of_one_le
  · apply (one_le_div (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) l)).mpr
    apply (Real.rpow_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hl0.le).trans
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_exp (add_nonneg hY
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    · exact center_one_le n hl0 hl1
        (NNReal.coe_pos.mpr (kernelProfileLipschitz_pos n (by norm_num) R))
        (Real.sqrt_nonneg _)
  · exact Real.one_le_exp (mul_nonneg (sub_pos.mpr hl1).le (profile_nonneg n R))

private theorem common_power_zero_one_le {l R Y D L0 L1 : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hY : 0 ≤ Y) (hD : 0 ≤ D) :
    1 ≤ kernelPowerComparisonOrConstant 0 l R Y D L0 L1 := by
  simp only [kernelPowerComparisonOrConstant, Nat.cast_zero, zero_div, zero_mul,
    zero_sub, add_zero]
  exact power_one_le 0 hl0 hl1 (add_nonneg hY (mul_nonneg (Real.sqrt_nonneg _) hD))

/-- The weighted coefficient retains its literal formula and is at least one in rank zero. -/
theorem one_le_weightedKernelComparisonConstant_zero {α₀ α₁ R Y D L0 L1 : ℝ}
    (hα : α₁ < α₀) (hα₀ : α₀ < 1) (hY : 0 ≤ Y) (hD : 0 ≤ D) :
    1 ≤ weightedKernelComparisonConstant 0 α₀ α₁ R Y D L0 L1 := by
  have hp : 0 < 1 - α₁ := sub_pos.mpr (hα.trans hα₀)
  have hl0 : 0 < (1 - α₀) / (1 - α₁) := div_pos (sub_pos.mpr hα₀) hp
  have hl1 : (1 - α₀) / (1 - α₁) < 1 :=
    (div_lt_one hp).mpr (sub_lt_sub_left hα 1)
  simp only [weightedKernelComparisonConstant, Nat.cast_zero, zero_div, zero_mul,
    mul_zero, add_zero, Real.exp_zero, mul_one]
  exact Real.one_le_rpow (common_power_zero_one_le hl0 hl1 hY hD) hp.le

/-- The original source-parameter coefficient is at least one in rank zero. -/
theorem one_le_structureComparisonConstant_zero (A Y D α₀ α₁ : ℝ)
    (hα : α₁ < α₀) (hα₀ : α₀ < 1) (hY : 0 ≤ Y) (hD : 0 ≤ D) :
    1 ≤ structureComparisonConstant 0 A Y D α₀ α₁ :=
  one_le_weightedKernelComparisonConstant_zero hα hα₀ hY hD

/-- The printed entropy-scale loss vanishes in rank zero; its coefficient is at least one. -/
theorem one_le_structureComparisonPrintedConstant_zero (A Y D α₀ α₁ : ℝ)
    (hα : α₁ < α₀) (hα₀ : α₀ < 1) (hY : 0 ≤ Y) (hD : 0 ≤ D) :
    1 ≤ structureComparisonPrintedConstant 0 A Y D α₀ α₁ := by
  simp only [structureComparisonPrintedConstant, Nat.cast_zero, zero_div, zero_mul,
    add_zero]
  exact one_le_structureComparisonConstant_zero A Y D α₀ α₁ hα hα₀ hY hD

private theorem sharp_power_zero_one_le {l R D L0 L1 : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hD : 0 ≤ D) :
    1 ≤ kernelPowerComparisonSharpConstant 0 l R D L0 L1 := by
  simp only [kernelPowerComparisonSharpConstant, Nat.cast_zero, zero_div, zero_mul,
    zero_sub, add_zero]
  apply power_one_le 0 hl0 hl1
  exact add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) hD))
    (mul_nonneg hl0.le (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

/-- The sharp weighted coefficient is at least one in rank zero, without an entropy budget. -/
theorem one_le_weightedKernelComparisonSharpConstant_zero (R D L0 L1 α₀ α₁ : ℝ)
    (hα : α₁ < α₀) (hα₀ : α₀ < 1) (hD : 0 ≤ D) :
    1 ≤ weightedKernelComparisonSharpConstant 0 α₀ α₁ R D L0 L1 := by
  have hp : 0 < 1 - α₁ := sub_pos.mpr (hα.trans hα₀)
  have hl0 : 0 < (1 - α₀) / (1 - α₁) := div_pos (sub_pos.mpr hα₀) hp
  have hl1 : (1 - α₀) / (1 - α₁) < 1 :=
    (div_lt_one hp).mpr (sub_lt_sub_left hα 1)
  simp only [weightedKernelComparisonSharpConstant, Nat.cast_zero, zero_div, zero_mul,
    mul_zero, add_zero, Real.exp_zero, mul_one]
  exact Real.one_le_rpow (sharp_power_zero_one_le hl0 hl1 hD) hp.le

end RicciFlow.Bamler.Structure
