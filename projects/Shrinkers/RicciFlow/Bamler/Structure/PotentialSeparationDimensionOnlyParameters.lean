/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.Centers
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Dimension-only separation distance from the center-ball entropy bound

The coefficient supplies both actual center separation and a logarithmic mass
lower bound strictly above the short-window relative-entropy upper bound.
Every choice depends only on dimension.
-/

set_option autoImplicit false
noncomputable section
open RicciFlow.Bamler.Variance

namespace RicciFlow.Bamler.Structure

def potentialSeparationDimensionOnlyDistance (n : ℕ) : ℝ :=
  max (8 * Real.sqrt (2 * Hn n)) (Real.sqrt (128 * Hn n) * Real.exp ((n : ℝ) + 11))

theorem potentialSeparationDimensionOnlyDistance_pos (n : ℕ) :
    0 < potentialSeparationDimensionOnlyDistance n := by
  exact (mul_pos (by norm_num : (0 : ℝ) < 8)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Hn_pos n)))).trans_le (le_max_left _ _)

theorem potentialSeparationDimensionOnlyDistance_spec (n : ℕ) {D₀ : ℝ}
    (hD : potentialSeparationDimensionOnlyDistance n ≤ D₀) :
    0 < D₀ ∧ 8 * Real.sqrt (2 * Hn n) ≤ D₀ ∧
      (n : ℝ) + 11 ≤ (1 / 2 : ℝ) * Real.log (D₀ ^ 2 / (32 * Hn n)) - Real.log 2 := by
  have hH : 0 < Hn n := Hn_pos n
  have hD0 : 0 < D₀ := (potentialSeparationDimensionOnlyDistance_pos n).trans_le hD
  have hcenter : 8 * Real.sqrt (2 * Hn n) ≤ D₀ := (le_max_left _ _).trans hD
  have hright : Real.sqrt (128 * Hn n) * Real.exp ((n : ℝ) + 11) ≤ D₀ :=
    (le_max_right _ _).trans hD
  have hroot : 0 < Real.sqrt (128 * Hn n) := by positivity
  have hlog : (n : ℝ) + 11 ≤ Real.log (D₀ / Real.sqrt (128 * Hn n)) := by
    apply (Real.le_log_iff_exp_le (div_pos hD0 hroot)).mpr
    apply (le_div_iff₀ hroot).mpr
    simpa only [mul_comm] using hright
  have hsplit : Real.log (128 * Hn n) = 2 * Real.log 2 + Real.log (32 * Hn n) := by
    calc
      _ = Real.log ((2 : ℝ) ^ 2 * (32 * Hn n)) := congrArg Real.log (by ring)
      _ = _ := by
        rw [Real.log_mul (by norm_num) (mul_pos (by norm_num) hH).ne', Real.log_pow]
        norm_num
  have heq : (1 / 2 : ℝ) * Real.log (D₀ ^ 2 / (32 * Hn n)) - Real.log 2 =
      Real.log (D₀ / Real.sqrt (128 * Hn n)) := by
    rw [Real.log_div (pow_ne_zero 2 hD0.ne') (mul_pos (by norm_num) hH).ne',
      Real.log_pow, Real.log_div hD0.ne' hroot.ne', Real.log_sqrt (by positivity), hsplit]
    ring
  exact ⟨hD0, hcenter, heq.symm ▸ hlog⟩

theorem potentialSeparationDimensionOnly_halfLogInvMass_lower (n : ℕ) {D₀ b : ℝ}
    (hD : potentialSeparationDimensionOnlyDistance n ≤ D₀)
    (hb : 0 < b) (hcap : b ≤ 32 * Hn n / D₀ ^ 2) :
    (n : ℝ) + 11 ≤ (1 / 2 : ℝ) * Real.log (1 / b) - Real.log 2 := by
  obtain ⟨hD0, _, hbound⟩ := potentialSeparationDimensionOnlyDistance_spec n hD
  have hH : 0 < Hn n := Hn_pos n
  have hratio : 0 < D₀ ^ 2 / (32 * Hn n) := by positivity
  have hinv : D₀ ^ 2 / (32 * Hn n) ≤ 1 / b := by
    simpa only [one_div, inv_div] using one_div_le_one_div_of_le hb hcap
  have hlog := Real.log_le_log hratio hinv
  exact hbound.trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1 / 2)) _)

end RicciFlow.Bamler.Structure
