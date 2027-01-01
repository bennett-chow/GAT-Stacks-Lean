/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-time heat bounds imply a Nash inequality -/
noncomputable section
namespace RicciFlow.Analysis.Sobolev

/-- Optimizing a heat-pairing estimate available only up to time `T` adds precisely
`A / T` to the energy. No estimate at larger times is needed. -/
theorem finite_time_nash {A E B C p T : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 0 < p) (hT : 0 < T)
    (hheat : ∀ t : ℝ, 0 < t → t ≤ T → A ≤ t * E + C * t ^ (-p) * B) :
    A ^ (p + 1) ≤ 2 ^ (p + 1) * C * (E + A / T) ^ p * B := by
  by_cases hAz : A = 0
  · subst A
    rw [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    positivity
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let F := E + A / T
  have hF : 0 < F := add_pos_of_nonneg_of_pos hE (div_pos hAp hT)
  have hEF : E ≤ F := le_add_of_nonneg_right (div_nonneg hA hT.le)
  let t := A / (2 * F)
  have ht : 0 < t := div_pos hAp (mul_pos (by norm_num) hF)
  have htF : t * F = A / 2 := by dsimp [t]; field_simp
  have htT : t ≤ T := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hF)).2
    have hAT : (A / T) * T = A := div_mul_cancel₀ A hT.ne'
    have heT : 0 ≤ E * T := mul_nonneg hE hT.le
    dsimp [F]
    nlinarith
  have hbound := hheat t ht htT
  have hsmall : t * E ≤ A / 2 := by
    calc _ ≤ t * F := mul_le_mul_of_nonneg_left hEF ht.le
         _ = _ := htF
  have hhalf : A / 2 ≤ C * t ^ (-p) * B := by linarith
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hmul := mul_le_mul_of_nonneg_right hhalf htp.le
  rw [Real.rpow_neg ht.le] at hmul
  have hcancel : (C * (t ^ p)⁻¹ * B) * t ^ p = C * B := by field_simp
  rw [hcancel] at hmul
  have hscaled : A * t ^ p ≤ 2 * C * B := by nlinarith
  rw [Real.div_rpow hA (mul_nonneg (by norm_num) hF.le) p] at hscaled
  have hden : 0 < (2 * F) ^ p := Real.rpow_pos_of_pos (mul_pos (by norm_num) hF) p
  have hfinal : A * A ^ p ≤ (2 * C * B) * (2 * F) ^ p := by
    apply (div_le_iff₀ hden).1
    simpa only [mul_div_assoc] using hscaled
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hF.le] at hfinal
  rw [Real.rpow_add_one hAz, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  dsimp [F] at hfinal
  nlinarith
end RicciFlow.Analysis.Sobolev
