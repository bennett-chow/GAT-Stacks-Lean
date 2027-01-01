/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting a distance between a time comparison and a spatial comparison

Here s is the time margin, t the lag, and a the nonnegative bound for
the linear part of the spatial cost. These are scalar minimization results.
The estimates for the two heat comparisons are separate inputs.
-/

open Set

namespace RicciFlow.Bamler

/-- The cost when the time comparison covers distance r out of d. -/
noncomputable def entropyPathCost (s t a d r : ℝ) : ℝ :=
  r ^ 2 / (4 * s) + (d - r) * a + (d - r) ^ 2 / (4 * t)

/-- Below the threshold, the time comparison takes the whole distance. -/
-- BEGIN READER entropyPathCost_at_right
theorem entropyPathCost_at_right {s t a d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : 0 ≤ d) (h : d ≤ 2 * s * a) :
    IsLeast (entropyPathCost s t a d '' Icc 0 d) (d ^ 2 / (4 * s)) := by
  refine ⟨⟨d, right_mem_Icc.mpr hd, by simp [entropyPathCost]⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hgap : 0 ≤ d - r := sub_nonneg.mpr hr.2
  have slope : 0 ≤ a - d / (2 * s) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have he : entropyPathCost s t a d r - d ^ 2 / (4 * s) =
      (d - r) * (a - d / (2 * s)) +
      (d - r) ^ 2 / (4 * s) + (d - r) ^ 2 / (4 * t) := by
    unfold entropyPathCost
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity
-- END READER entropyPathCost_at_right

/-- Above the threshold, completing the square locates the admissible split. -/
-- BEGIN READER entropyPathCost_at_split
theorem entropyPathCost_at_split {s t a d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h : 2 * s * a ≤ d) :
    IsLeast (entropyPathCost s t a d '' Icc 0 d)
      ((d + 2 * t * a) ^ 2 / (4 * (s + t)) - t * a ^ 2) := by
  let b := s * (d + 2 * t * a) / (s + t)
  have hb : b ∈ Icc (0 : ℝ) d := by
    unfold b
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left h ht.le]
  have he (r : ℝ) : entropyPathCost s t a d r =
      (d + 2 * t * a) ^ 2 / (4 * (s + t)) - t * a ^ 2 +
      (s + t) * (r - b) ^ 2 / (4 * s * t) := by
    unfold entropyPathCost b
    field_simp
    ring
  refine ⟨⟨b, hb, by simp [he]⟩, ?_⟩
  rintro _ ⟨r, _, rfl⟩
  rw [he]
  exact le_add_of_nonneg_right (by positivity)
-- END READER entropyPathCost_at_split

end RicciFlow.Bamler
