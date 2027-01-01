/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The exact buffer factor used to keep entropy pinching inside a neck. -/

namespace CheegerJiangNaber

/-- A pinching tolerance `σ=4δ` fits both test radii into the actual neck
interval `[δr,δ⁻¹]` for every positive `t∈[r²/4,2]`. The unbuffered radius
`√t` also lies in that interval. No entropy value at zero is introduced. -/
theorem buffered_neck_pinching_scales {δ r t : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    (hr : 0 ≤ r) (ht : 0 < t) (hfloor : r ^ 2 / 4 ≤ t) (ht2 : t ≤ 2) :
    δ * r ≤ Real.sqrt t * (4 * δ) ∧
    Real.sqrt t * (4 * δ) ≤ Real.sqrt t * (4 * δ)⁻¹ ∧
    Real.sqrt t * (4 * δ)⁻¹ ≤ δ⁻¹ ∧
    δ * r ≤ Real.sqrt t ∧ Real.sqrt t ≤ δ⁻¹ := by
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hs2 := Real.sq_sqrt ht.le
  have hrS : r ≤ 2 * Real.sqrt t := by nlinarith
  have hsbound : Real.sqrt t ≤ 2 := by nlinarith
  have hσ : 0 < 4 * δ := by positivity
  have hσ1 : 4 * δ ≤ 1 := by linarith
  have hσinv : 4 * δ ≤ (4 * δ)⁻¹ :=
    hσ1.trans ((one_le_inv₀ hσ).mpr hσ1)
  have hinv : 2 ≤ δ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hb : Real.sqrt t * (4 * δ)⁻¹ = (Real.sqrt t / 4) * δ⁻¹ := by
    field_simp
  refine ⟨?_, mul_le_mul_of_nonneg_left hσinv hs, ?_, ?_, hsbound.trans hinv⟩
  · have hh := mul_le_mul_of_nonneg_left hrS hδ.le
    nlinarith [mul_nonneg hδ.le hs]
  · rw [hb]
    exact (mul_le_mul_of_nonneg_right (show Real.sqrt t / 4 ≤ 1 by linarith)
      (inv_pos.mpr hδ).le).trans_eq (one_mul _)
  · have hh := mul_le_mul_of_nonneg_right hδsmall hr
    nlinarith

end CheegerJiangNaber
