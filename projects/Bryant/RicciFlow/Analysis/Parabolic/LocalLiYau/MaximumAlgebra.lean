/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.CutoffMaximumAlgebra

/-! # Absorbing the drift in a local parabolic Li--Yau maximum -/
namespace RicciFlow.Analysis.Parabolic

/-- The quadratic term of the parameter-two Li--Yau quantity absorbs the
cutoff drift and the negative Ricci contribution with dimensional constants. -/
theorem liYau_cutoff_quadratic_bound {n κ A L F Z c : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hc : c ^ 2 ≤ A * Z)
    (hquad : (F + Z) ^ 2 ≤ 2 * n * (L * F + 2 * κ * Z - 2 * F * c)) :
    F ≤ 2 * n * (L + 2 * n * A + 2 * κ) := by
  have hy := RicciFlow.Analysis.Elliptic.cutoff_drift_young
    (mul_pos (by norm_num : (0 : ℝ) < 2) hn) hA hZ hc
  have hcross := mul_le_mul_of_nonneg_left hy (mul_nonneg (by positivity : 0 ≤ 2 * n) hF)
  have hcancel : (2 * n) * (Z / (2 * n)) = Z := by field_simp
  have hlinear : F ^ 2 + F * Z + Z ^ 2 ≤
      2 * n * (L + 2 * n * A) * F + 4 * n * κ * Z := by
    have heq : (2 * n * F) * (Z / (2 * n) + 2 * n * A) =
        F * Z + 4 * n ^ 2 * A * F := by
      calc
        _ = F * ((2 * n) * (Z / (2 * n))) + 4 * n ^ 2 * A * F := by ring
        _ = _ := by rw [hcancel]
    rw [heq] at hcross
    nlinarith only [hquad, hcross]
  by_contra hnot
  have hbig : 2 * n * (L + 2 * n * A + 2 * κ) < F := lt_of_not_ge hnot
  have hpos : 0 < F := lt_of_le_of_lt (by positivity) hbig
  have hκF : 4 * n * κ < F := by
    have hz : 0 ≤ 2 * n * (L + 2 * n * A) := by positivity
    nlinarith only [hbig, hz]
  have hLFF : (2 * n * (L + 2 * n * A)) * F < F ^ 2 := by
    have hle : 2 * n * (L + 2 * n * A) < F := by
      nlinarith [mul_nonneg hn.le hκ]
    simpa only [pow_two] using mul_lt_mul_of_pos_right hle hpos
  have hκZ := mul_le_mul_of_nonneg_right hκF.le hZ
  nlinarith only [hlinear, hLFF, hκZ, sq_nonneg Z]

/-- The scalar consequences of a positive parabolic cutoff maximum give the
local parameter-two Li--Yau bound. All derivatives and inner products enter
through the evolution, product-gradient and product-operator identities. -/
theorem liYau_cutoff_bound_of_differential_data
    {n t κ A B η G Y Gt LG Lη c cG cη Gη : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : 0 < η) (hη1 : η ≤ 1) (hG : 0 ≤ G) (hY : 0 ≤ Y)
    (hevol : Gt - LG ≤ 2 * cG - (1 / (2 * n)) * (G + Y) ^ 2 + 2 * κ * Y)
    (hgradf : η * cG + G * c = 0)
    (hgradη : η * cη + G * Gη = 0)
    (hpar : 0 ≤ η * G / t + η * (Gt - LG) - G * Lη - 2 * cη)
    (hlower : -B ≤ Lη) (hcut : Gη ≤ A * η) (hcs : c ^ 2 ≤ Y * Gη) :
    η * G ≤ 2 * n * (1 / t + B + (2 + 2 * n) * A + 2 * κ) := by
  have hcs' : c ^ 2 ≤ A * (η * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left hcut hY]
  have hb := mul_le_mul_of_nonneg_left hevol (sq_nonneg η)
  have hl := mul_le_mul_of_nonneg_left hpar hη.le
  have hg := congrArg (fun z : ℝ => η * z) hgradf
  have hLb := mul_le_mul_of_nonneg_left hlower (mul_nonneg hη.le hG)
  have hGb := mul_le_mul_of_nonneg_left hcut (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hG)
  have hRic := mul_le_mul_of_nonneg_left hη1
    (mul_nonneg (by positivity : 0 ≤ 2 * κ) (mul_nonneg hη.le hY))
  have hTime := mul_le_mul_of_nonneg_left hη1 (div_nonneg (mul_nonneg hη.le hG) ht.le)
  have hraw : (1 / (2 * n)) * (η * G + η * Y) ^ 2 ≤
      (1 / t + B + 2 * A) * (η * G) + 2 * κ * (η * Y) - 2 * (η * G) * c := by
    simp only [div_eq_mul_inv] at hb hl hTime ⊢
    nlinarith only [hb, hl, hg, hgradη, hLb, hGb, hRic, hTime]
  have hquad : (η * G + η * Y) ^ 2 ≤
      2 * n * ((1 / t + B + 2 * A) * (η * G) +
        2 * κ * (η * Y) - 2 * (η * G) * c) := by
    rw [one_div, inv_mul_eq_div] at hraw
    exact (div_le_iff₀ (mul_pos (by norm_num) hn)).1 hraw |>.trans_eq (mul_comm _ _)
  have hbound := liYau_cutoff_quadratic_bound hn hκ hA (by positivity)
    (mul_nonneg hη.le hG) (mul_nonneg hη.le hY) hcs' hquad
  convert hbound using 1
  ring

end RicciFlow.Analysis.Parabolic
