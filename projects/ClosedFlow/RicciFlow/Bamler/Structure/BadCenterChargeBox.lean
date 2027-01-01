/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Matching the projected box with the charged ball

For one stopping center in Bamler III, Proposition 17.3, the projected
spacetime box of the fivefold ball has volume at most `C (5R)^4 / det A_{5R}`
in dimension four. Relative growth `det A_ρ ≤ C_g (5R/ρ)^b det A_{5R}` and a
charged-ball mass `μ ≥ c ρ^4 (R/ρ)^(4+b) / det A_ρ` then give the Vitali
charge inequality with a constant independent of the center and radius.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace RicciFlow.Bamler.Structure

/-- Real form of the box-to-charge comparison. -/
theorem projected_box_le_const_mul_charge_real
    {Cbox Cg c b ρ R d5 dρ V m : ℝ}
    (hCbox : 0 ≤ Cbox) (hCg : 0 ≤ Cg) (hc : 0 < c)
    (hρ : 0 < ρ) (hR : 0 < R) (hd5 : 0 < d5) (hdρ : 0 < dρ)
    (hbox : V ≤ Cbox * (5 * R) ^ 4 / d5)
    (hgrowth : dρ ≤ Cg * (5 * R / ρ) ^ b * d5)
    (hmass : c * ρ ^ 4 * (R / ρ) ^ (4 + b) / dρ ≤ m) :
    V ≤ (Cbox * Cg * 5 ^ (4 + b) / c) * m := by
  have hRρ : 0 < R / ρ := div_pos hR hρ
  have h5 : (5 * R / ρ) ^ b = 5 ^ b * (R / ρ) ^ b := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) hRρ.le]
  have hpow : (R / ρ) ^ (4 + b) = (R / ρ) ^ (4 : ℝ) * (R / ρ) ^ b :=
    Real.rpow_add hRρ _ _
  have h4 : (R / ρ) ^ (4 : ℝ) = R ^ 4 / ρ ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
  have h54 : (5 : ℝ) ^ (4 + b) = 5 ^ 4 * 5 ^ b := by
    rw [Real.rpow_add (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  -- V * d5 ≤ Cbox (5R)^4 and dρ ≤ Cg 5^b (R/ρ)^b d5
  have hV : V * d5 ≤ Cbox * (5 * R) ^ 4 := by
    have := (le_div_iff₀ hd5).mp hbox; linarith only [this]
  have hm : c * ρ ^ 4 * (R / ρ) ^ (4 + b) ≤ m * dρ := (div_le_iff₀ hdρ).mp hmass
  rw [hpow, h4] at hm
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρ 4
  have hm' : c * R ^ 4 * (R / ρ) ^ b ≤ m * dρ := by
    have : c * ρ ^ 4 * (R ^ 4 / ρ ^ 4 * (R / ρ) ^ b) = c * R ^ 4 * (R / ρ) ^ b := by
      field_simp
    linarith only [hm, this]
  have hm0 : 0 ≤ m := by
    have : 0 ≤ c * ρ ^ 4 * (R / ρ) ^ (4 + b) / dρ := by positivity
    linarith only [this, hmass]
  have hg : dρ ≤ Cg * 5 ^ b * (R / ρ) ^ b * d5 := by rw [h5] at hgrowth; linarith only [hgrowth]
  -- combine: c R^4 (R/ρ)^b V ≤ m dρ V ≤ m Cg 5^b (R/ρ)^b d5 V ≤ m Cg 5^b (R/ρ)^b Cbox 5^4 R^4
  have hs : 0 < c * R ^ 4 * (R / ρ) ^ b := by positivity
  have hVn : V ≤ 0 ∨ 0 < V := le_or_gt V 0
  rcases hVn with hV0 | hVp
  · have : 0 ≤ (Cbox * Cg * 5 ^ (4 + b) / c) * m := by positivity
    linarith only [this, hV0]
  have key : c * R ^ 4 * (R / ρ) ^ b * V ≤
      (Cbox * Cg * 5 ^ (4 + b)) * m * (R ^ 4 * (R / ρ) ^ b) := by
    have e1 : c * R ^ 4 * (R / ρ) ^ b * V ≤ m * dρ * V :=
      mul_le_mul_of_nonneg_right hm' hVp.le
    have e2 : m * dρ * V ≤ m * (Cg * 5 ^ b * (R / ρ) ^ b * d5) * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hm0) hVp.le
    have e3 : m * (Cg * 5 ^ b * (R / ρ) ^ b * d5) * V =
        m * (Cg * 5 ^ b * (R / ρ) ^ b) * (V * d5) := by ring
    have e4 : m * (Cg * 5 ^ b * (R / ρ) ^ b) * (V * d5) ≤
        m * (Cg * 5 ^ b * (R / ρ) ^ b) * (Cbox * (5 * R) ^ 4) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have e5 : m * (Cg * 5 ^ b * (R / ρ) ^ b) * (Cbox * (5 * R) ^ 4) =
        (Cbox * Cg * 5 ^ (4 + b)) * m * (R ^ 4 * (R / ρ) ^ b) := by
      rw [h54]; ring
    linarith only [e1, e2, e3, e4, e5]
  have hs' : 0 < R ^ 4 * (R / ρ) ^ b := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have := (mul_le_mul_iff_of_pos_right hs').mp (by nlinarith only [key] :
    V * c * (R ^ 4 * (R / ρ) ^ b) ≤ Cbox * Cg * 5 ^ (4 + b) * m * (R ^ 4 * (R / ρ) ^ b))
  linarith only [this]

end RicciFlow.Bamler.Structure
