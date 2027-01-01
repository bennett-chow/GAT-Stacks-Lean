/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keeping one arc at the antipode

In an arclength coordinate centered at the antipode of a circle of length two,
the two arcs have lengths 1+s and 1-s for |s| ≤ 1. We study the resulting
real functions. The algebra extends to all real s.
-/

namespace RicciFlow.CircleSupport

/-- Squared length along the chosen arc. -/
noncomputable def chosen (s : ℝ) : ℝ := (1 + s) ^ 2

/-- Take the smaller squared length at each position. -/
noncomputable def envelope (s : ℝ) : ℝ := min (chosen s) ((1 - s) ^ 2)

/-- The price of keeping the same arc past the antipode. -/
theorem support_gap (s : ℝ) : chosen s - envelope s = 4 * max s 0 := by
  unfold envelope chosen
  rcases le_total s 0 with h | h
  · rw [min_eq_left (by linarith), max_eq_right h]
    ring
  · rw [min_eq_right (by linarith), max_eq_left h]
    ring

/-- The chosen branch is an upper support at zero with second derivative two. -/
theorem support_at_zero :
    (∀ s : ℝ, envelope s ≤ chosen s) ∧ envelope 0 = chosen 0 ∧
    HasDerivAt chosen 2 0 ∧ HasDerivAt (deriv chosen) 2 0 := by
  have hd (s : ℝ) : HasDerivAt chosen (2 * (1 + s)) s := by
    simpa [chosen, Pi.pow_def] using! (((hasDerivAt_id' s).const_add (1 : ℝ)).pow 2)
  have he : deriv chosen = fun s => 2 * (1 + s) := funext fun s => (hd s).deriv
  refine ⟨fun s => min_le_left _ _, by simp [envelope, chosen], ?_, ?_⟩
  · simpa using hd 0
  · rw [he]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul 2)

end RicciFlow.CircleSupport
