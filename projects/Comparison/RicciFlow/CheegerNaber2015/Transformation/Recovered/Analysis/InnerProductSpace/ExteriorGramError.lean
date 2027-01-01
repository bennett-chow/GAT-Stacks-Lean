/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-! Unit exterior-volume errors controlled by actual Gram determinants. -/
noncomputable section

namespace exteriorPower
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Unit exterior-volume error is bounded by the unit Gram-determinant error. -/
theorem abs_norm_ιMulti_sub_one_le_abs_gram_det_sub_one (u : Fin n → E) :
    |‖ιMulti ℝ n u‖ - 1| ≤ |(Matrix.gram ℝ u).det - 1| := by
  have hs : (Matrix.gram ℝ u).det = ‖ιMulti ℝ n u‖ ^ 2 := by
    rw [← inner_ιMulti_self, real_inner_self_eq_norm_sq]
  rw [hs]
  have hn := norm_nonneg (ιMulti ℝ n u)
  have he : ‖ιMulti ℝ n u‖ ^ 2 - 1 =
      (‖ιMulti ℝ n u‖ - 1) * (‖ιMulti ℝ n u‖ + 1) := by ring
  rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ‖ιMulti ℝ n u‖ + 1)]
  nlinarith [abs_nonneg (‖ιMulti ℝ n u‖ - 1)]

end exteriorPower

