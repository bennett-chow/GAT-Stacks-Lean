/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A fixed smooth radial observable for the boundary domain in Theorem 8.78. -/
noncomputable section
open Set
open scoped ContDiff
namespace DifferentialGeometry.FourManifold

private def floorRadius (t : ℝ) : ℝ := 5 / 4 + Real.smoothTransition (8*(t-5 / 4))*(t-5 / 4)
private def capRadius (t : ℝ) : ℝ := 7 / 4 - Real.smoothTransition (8*(7 / 4-t))*(7 / 4-t)

/-- A fixed smooth function, constant near the two ends of the annulus and equal to the
radius on a whole neighborhood of every permitted slicing sphere. -/
def collarRadiusProfile (t : ℝ) : ℝ := capRadius (floorRadius t)

theorem contDiff_collarRadiusProfile : ContDiff ℝ ∞ collarRadiusProfile := by
  unfold collarRadiusProfile floorRadius capRadius
  fun_prop (disch := exact Real.smoothTransition.contDiff)

private theorem floorRadius_low {t : ℝ} (h : t ≤ 5 / 4) : floorRadius t = 5 / 4 := by
  simp [floorRadius,Real.smoothTransition.zero_of_nonpos (show 8*(t-5 / 4) ≤ 0 by linarith)]

private theorem floorRadius_high {t : ℝ} (h : 11 / 8 ≤ t) : floorRadius t = t := by
  rw [floorRadius,Real.smoothTransition.one_of_one_le (show 1 ≤ 8*(t-5 / 4) by linarith)]
  ring

private theorem capRadius_low {t : ℝ} (h : t ≤ 13 / 8) : capRadius t = t := by
  rw [capRadius,Real.smoothTransition.one_of_one_le (show 1 ≤ 8*(7 / 4-t) by linarith)]
  ring

private theorem capRadius_high {t : ℝ} (h : 7 / 4 ≤ t) : capRadius t = 7 / 4 := by
  simp [capRadius,Real.smoothTransition.zero_of_nonpos (show 8*(7 / 4-t) ≤ 0 by linarith)]

theorem collarRadiusProfile_low {t : ℝ} (h : t ≤ 5 / 4) : collarRadiusProfile t = 5 / 4 := by
  rw [collarRadiusProfile,floorRadius_low h,capRadius_low (by norm_num : (5 / 4:ℝ) ≤ 13 / 8)]

theorem collarRadiusProfile_high {t : ℝ} (h : 7 / 4 ≤ t) : collarRadiusProfile t = 7 / 4 := by
  rw [collarRadiusProfile,floorRadius_high (by linarith : 11 / 8 ≤ t),capRadius_high h]

theorem collarRadiusProfile_middle {t : ℝ} (h : t ∈ Icc (11 / 8 : ℝ) (13 / 8)) :
    collarRadiusProfile t = t := by
  rw [collarRadiusProfile,floorRadius_high h.1,capRadius_low h.2]

private theorem floorRadius_le {t : ℝ} (h : t ≤ 11 / 8) : floorRadius t ≤ 11 / 8 := by
  by_cases hh : t ≤ 5 / 4
  · rw [floorRadius_low hh]; norm_num
  have ht := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (8*(t-5 / 4))) (by linarith :
    0 ≤ t-5 / 4)
  dsimp [floorRadius]; linarith

private theorem le_capRadius {t : ℝ} (h : 13 / 8 ≤ t) : 13 / 8 ≤ capRadius t := by
  by_cases hh : 7 / 4 ≤ t
  · rw [capRadius_high hh]; norm_num
  have ht := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (8*(7 / 4-t))) (by linarith :
    0 ≤ 7 / 4-t)
  dsimp [capRadius]; linarith

/-- Throughout the middle range the smooth observable distinguishes either side and
the exact position of the unmodified radial level. -/
theorem collarRadiusProfile_compare {r : ℝ} (hr : r ∈ Ioo (11 / 8 : ℝ) (13 / 8)) (t : ℝ) :
    (collarRadiusProfile t < r ↔ t < r) ∧ (collarRadiusProfile t = r ↔ t = r) := by
  rcases le_or_gt t (11 / 8) with h | h
  · have ht := floorRadius_le h
    rw [collarRadiusProfile,capRadius_low (by linarith : floorRadius t ≤ 13 / 8)]
    exact ⟨iff_of_true (ht.trans_lt hr.1) (h.trans_lt hr.1),
      iff_of_false (ht.trans_lt hr.1).ne (h.trans_lt hr.1).ne⟩
  rcases le_or_gt t (13 / 8) with h' | h'
  · rw [collarRadiusProfile_middle ⟨h.le,h'⟩]; exact ⟨Iff.rfl,Iff.rfl⟩
  · rw [collarRadiusProfile,floorRadius_high h.le]
    have h₁ := hr.2.trans_le (le_capRadius h'.le)
    have h₂ := hr.2.trans h'
    exact ⟨iff_of_false h₁.not_gt h₂.not_gt,iff_of_false h₁.ne' h₂.ne'⟩

end DifferentialGeometry.FourManifold
