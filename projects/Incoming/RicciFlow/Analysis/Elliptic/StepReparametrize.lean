/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution

/-! # Two clocks for the same output

Keep both the measure defining the equation and the class of the output
fixed. Moving the input a fraction t toward the output exactly compensates
for shortening the time by that fraction. This is an identity of densities.
-/

open Set

namespace MeasureTheory

/-- Recover the input at the original step length from the shorter
step's input a and its output u. -/
noncomputable def restoredInput {X : Type*} (t : ℝ) (a u : X → ℝ) (x : X) : ℝ :=
  (a x - t * u x) / (1 - t)

namespace SolvesExponentialStep

variable {X : Type*} [MeasurableSpace X] {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {μ : Measure X} {h t : ℝ} {a u : X → ℝ}

/-- The new input lies on the segment from the old input to the solution
when the step is shortened by a fraction t in the unit interval. -/
theorem shorten (sol : SolvesExponentialStep P m μ h a u) (hh : 0 < h) (ht : t < 1) :
    SolvesExponentialStep P m μ ((1 - t) * h) (fun x => (1 - t) * a x + t * u x) u := by
  refine ⟨sol.1, sol.2.trans ?_⟩
  unfold exponentialStep
  congr 1
  funext x
  congr 2
  have : 0 < 1 - t := sub_pos.mpr ht
  field_simp
  ring

/-- Changing back to the full length requires no new existence theorem. -/
theorem restore (sol : SolvesExponentialStep P m μ ((1 - t) * h) a u)
    (hh : 0 < h) (ht : t < 1) :
    SolvesExponentialStep P m μ h (restoredInput t a u) u := by
  refine ⟨sol.1, sol.2.trans ?_⟩
  unfold exponentialStep
  congr 1
  funext x
  congr 2
  unfold restoredInput
  have : 0 < 1 - t := sub_pos.mpr ht
  field_simp
  ring

end SolvesExponentialStep

/-- The cost of restoring a clock is small if the short output is bounded.
No bound on the size of the target v enters this calculation. -/
theorem abs_restoredInput_sub_le {X : Type*} {a u v : X → ℝ} {x : X} {B t : ℝ}
    (ht : 0 < t) (half : t ≤ 1 / 2) (ha : |a x - (1 - t) * v x| ≤ t)
    (hu : |u x| ≤ B) : |restoredInput t a u x - v x| ≤ 2 * t * (1 + B) := by
  have hp : 0 < 1 - t := by linarith
  have eq : restoredInput t a u x - v x =
      ((a x - (1 - t) * v x) - t * u x) / (1 - t) := by
    unfold restoredInput
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos ht]
  apply (add_le_add ha (mul_le_mul_of_nonneg_left hu ht.le)).trans
  have hb := (abs_nonneg _).trans hu
  nlinarith [mul_le_mul_of_nonneg_right half (show 0 ≤ t * (1 + B) by positivity)]

end MeasureTheory
