/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting

/-! # Ordered subintervals of a splitting band with large tolerance -/

set_option autoImplicit false
open Set

namespace RicciFlow.Bamler.Structure

/-- An ordered interval inside a splitting band with epsilon at least one
has equal endpoints. This includes zero radius and needs no geometric data. -/
theorem eq_of_Icc_subset_splitting_band_of_one_le
    {T ε r s d : ℝ} (hε : 1 ≤ ε) (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) : s = d := by
  have hε0 : 0 < ε := zero_lt_one.trans_le hε
  have hi : ε⁻¹ ≤ ε := ((inv_le_one₀ hε0).mpr hε).trans hε
  have horder : splittingEnd T ε r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hi (sq_nonneg r)) T
  have hs := (hband (left_mem_Icc.mpr hsd)).1
  have hd := (hband (right_mem_Icc.mpr hsd)).2
  exact le_antisymm hsd (hd.trans (horder.trans hs))

end RicciFlow.Bamler.Structure
