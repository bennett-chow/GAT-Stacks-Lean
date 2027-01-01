/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Explicit logarithmic losses away from zero. -/

namespace RicciFlow.Analysis

/-- A common positive lower bound gives an explicit Lipschitz bound for log. -/
theorem abs_log_sub_log_le_div {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have step {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) (hxy : x ≤ y) :
      |Real.log x - Real.log y| ≤ |x - y| / c := by
    have hx0 := hc.trans_le hx
    have hy0 := hc.trans_le hy
    have hh := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at hh
    have hlog := Real.log_le_log hx0 hxy
    calc
      |Real.log x - Real.log y| = Real.log y - Real.log x := by
        rw [abs_of_nonpos (sub_nonpos.mpr hlog)]; ring
      _ ≤ y / x - 1 := hh
      _ = (y - x) / x := by field_simp
      _ ≤ (y - x) / c := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hc hx
      _ = |x - y| / c := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  rcases le_total a b with hab | hba
  · exact step ha hb hab
  · simpa only [abs_sub_comm] using step hb ha hba

/-- Two logarithmic approximations and one positive ratio lower bound give the
explicit error budget; neither small logarithmic difference nor entropy drop
is an additional hypothesis. -/
theorem abs_sub_le_of_log_approximations {u v a b c εa εb : ℝ}
    (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b)
    (hua : |u - Real.log a| ≤ εa) (hvb : |v - Real.log b| ≤ εb) :
    |u - v| ≤ εa + |a - b| / c + εb := by
  calc
    |u - v| = |(u - Real.log a) + (Real.log a - Real.log b) + (Real.log b - v)| := by
      congr 1; ring
    _ ≤ |u - Real.log a| + |Real.log a - Real.log b| + |Real.log b - v| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ εa + |a - b| / c + εb :=
      add_le_add (add_le_add hua (abs_log_sub_log_le_div hc ha hb))
        (by simpa only [abs_sub_comm] using hvb)

end RicciFlow.Analysis
