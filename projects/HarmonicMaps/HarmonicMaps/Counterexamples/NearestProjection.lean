/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Global nearest points are not controlled by one local graph patch

Two parallel lines at heights `-a` and `2+a/2` agree with the lower line inside
the ball of radius two. Yet a point inside the unit ball has two distinct global
nearest points. The height `a` can be arbitrarily small. This is the obstruction
to the unrestricted `argmin` in Chow--Jiang--Naber, Chapter2,
`l:graphical_submanifold:projection`, received-2026-10-23. A projection onto the
controlled local graph is a different statement.
-/
open Set
noncomputable section
namespace Counterexample
local notation "E" => EuclideanSpace ℝ (Fin 2)
private def verticalPoint (a : ℝ) : E := WithLp.toLp 2 ![0, a]
private theorem verticalPoint_dist (a b : ℝ) :
    dist (verticalPoint a) (verticalPoint b) = |a - b| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [verticalPoint, Fin.sum_univ_two, PiLp.sub_apply, Real.sqrt_sq_eq_abs]

/-- A point in the unit ball has two global minimizers on a union of two
parallel lines, although the upper line lies entirely outside the ball of radius two. -/
theorem two_parallel_lines_nonunique_nearest_point {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ y p q : E, ‖y‖ < 1 ∧ p ≠ q ∧
      p 1 = -a ∧ q 1 = 2 + a / 2 ∧
      dist y p = dist y q ∧
      (∀ z : E, z 1 = -a ∨ z 1 = 2 + a / 2 → dist y p ≤ dist y z) ∧
      ∀ z : E, z 1 = 2 + a / 2 → 2 < ‖z‖ := by
  refine ⟨verticalPoint (1 - a / 4), verticalPoint (-a), verticalPoint (2 + a / 2),
    ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · have h : ‖verticalPoint (1 - a / 4)‖ = |1 - a / 4| := by
      simp [verticalPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    rw [h, abs_of_pos (by linarith)]
    linarith
  · intro h
    have h1 := congrArg (fun z : E => z 1) h
    change -a = 2 + a / 2 at h1
    linarith
  · rw [verticalPoint_dist, verticalPoint_dist, abs_of_pos (by linarith), abs_of_neg (by linarith)]
    ring
  · intro z hz
    rw [verticalPoint_dist, abs_of_pos (by linarith)]
    have h := PiLp.norm_apply_le (verticalPoint (1 - a / 4) - z) 1
    rw [← dist_eq_norm] at h
    change |(1 - a / 4) - z 1| ≤ dist (verticalPoint (1 - a / 4)) z at h
    rcases hz with hz | hz
    · rw [hz, abs_of_pos (by linarith)] at h
      exact h
    · rw [hz, abs_of_neg (by linarith)] at h
      linarith
  · intro z hz
    have h := PiLp.norm_apply_le z 1
    rw [hz, Real.norm_eq_abs, abs_of_pos (by linarith)] at h
    linarith

end Counterexample
