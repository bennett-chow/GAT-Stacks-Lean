/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Closing an interval of potentials into a circle

One constant branch suffices in a semipositive spatial background.
Only values of the input on a bounded interval enter the construction.
-/

open Set

namespace Real

/-- Subtract the quadratic and cut off from below by a constant. -/
noncomputable def stripCap {X : Type*} (v : X → ℝ → ℝ) (C K : ℝ) (x : X) (r : ℝ) : ℝ :=
  max (v x r - 2 * C * r ^ 2) (-K)

/-- Given any smaller closed strip, the cap agrees with the corrected
input there and is a single constant on collars of both ends.
The same constants apply to all spatial points. -/
theorem exists_stripCap {X : Type*} {v : X → ℝ → ℝ} {s R B : ℝ}
    (hs : 0 ≤ s) (hr : s < R) (hb : 0 ≤ B)
    (bound : ∀ x r, |r| ≤ R → |v x r| ≤ B) :
    ∃ (t C K : ℝ), s < t ∧ t < R ∧ 0 < C ∧
      (∀ x r, |r| ≤ s → stripCap v C K x r = v x r - 2 * C * r ^ 2) ∧
      ∀ x r, t ≤ |r| → |r| ≤ R → stripCap v C K x r = -K := by
  obtain ⟨t, st, tr⟩ := exists_between hr
  have gap : 0 < t ^ 2 - s ^ 2 := by nlinarith
  let C := (B + 1) / (t ^ 2 - s ^ 2)
  have hc : 0 < C := by unfold C; positivity
  have price : C * (t ^ 2 - s ^ 2) = B + 1 := div_mul_cancel₀ _ gap.ne'
  refine ⟨t, C, B + 2 * C * s ^ 2, st, tr, hc, ?_, ?_⟩
  · intro x r h
    apply max_eq_left
    have sq : r ^ 2 ≤ s ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg r) h 2
    linarith [mul_le_mul_of_nonneg_left sq hc.le, (abs_le.mp (bound x r (h.trans hr.le))).1]
  · intro x r h h'
    apply max_eq_right
    have sq : t ^ 2 ≤ r ^ 2 := by
      simpa using pow_le_pow_left₀ (hs.trans st.le) h 2
    linarith [mul_le_mul_of_nonneg_left sq hc.le, (abs_le.mp (bound x r h')).2]

/-- An order preserving step that respects constants is nonexpansive.
Only admissible functions and their constant translates are tested. -/
theorem abs_sub_le_of_monotone_translation {X : Type*} {T : (X → ℝ) → X → ℝ}
    {P : Set (X → ℝ)} (order : MonotoneOn T P)
    (shift : ∀ f ∈ P, ∀ c : ℝ, (fun x => f x + c) ∈ P ∧
      ∀ x, T (fun y => f y + c) x = T f x + c)
    {f g : X → ℝ} (hf : f ∈ P) (hg : g ∈ P)
    {B : ℝ} (bound : ∀ x, |f x - g x| ≤ B) (x : X) :
    |T f x - T g x| ≤ B := by
  have fg : f ≤ fun y => g y + B := fun y => by linarith [(abs_le.mp (bound y)).2]
  have gf : g ≤ fun y => f y + B := fun y => by linarith [(abs_le.mp (bound y)).1]
  have up := order hf (shift g hg B).1 fg x
  have lo := order hg (shift f hf B).1 gf x
  rw [(shift g hg B).2] at up
  rw [(shift f hf B).2] at lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Real
