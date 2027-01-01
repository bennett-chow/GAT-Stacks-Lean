/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The Killing field on a product of two differently scaled Hamilton cigars

We prove the velocity and return criterion for the planar rotations, then
compare common return times at two choices of scale. The text derives the
field and the geometric product soliton equation.
-/

namespace RicciFlow.Geometry.CigarPeriods

open Complex
open scoped Real

/-- The rotation in a cigar scaled by the positive real number a, at parameter s. -/
noncomputable def rotate (a s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((-2 * I / (a : ℂ)) * (s : ℂ)) * z

/-- Differentiating the rotation gives the velocity at the moving point. -/
-- BEGIN READER rotation_velocity
theorem rotation_velocity (a s : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => rotate a t z) ((-2 * I / (a : ℂ)) * rotate a s z) s := by
  have ht := (hasDerivAt_id' s).ofReal_comp
  have he := ((ht.const_mul (-2 * I / (a : ℂ))).cexp).mul_const z
  unfold rotate
  convert he using 1
  push_cast
  ring
-- END READER rotation_velocity

/-- A full return to a nonzero coordinate is equivalent to an integer number of turns. -/
-- BEGIN READER return_iff
theorem return_iff {a : ℝ} (ha : 0 < a) (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    rotate a s z = z ↔ ∃ k : ℤ, s = k * (π * a) := by
  have han : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  unfold rotate
  constructor
  · intro h
    have he := mul_right_cancel₀ hz (h.trans (one_mul z).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
    refine ⟨-k, ?_⟩
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ (show (2 : ℂ) * I ≠ 0 from mul_ne_zero two_ne_zero I_ne_zero)
    calc
      (s : ℂ) * (2 * I) = -(((-2 * I / (a : ℂ)) * s) * a) := by field_simp
      _ = _ := by rw [hk]; ring
  · rintro ⟨k, rfl⟩
    suffices Complex.exp ((-2 * I / (a : ℂ)) * ((↑k * (π * a) : ℝ) : ℂ)) = 1 by
      rw [this, one_mul]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-k, ?_⟩
    push_cast
    field_simp
-- END READER return_iff

/-- For scales one and two, the displayed time returns both marks. -/
-- BEGIN READER double_return
theorem double_return {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    rotate 1 (2 * π) z = z ∧ rotate 2 (2 * π) w = w := by
  constructor
  · apply (return_iff one_pos _ hz).mpr
    exact ⟨2, by push_cast; ring⟩
  · apply (return_iff two_pos _ hw).mpr
    exact ⟨1, by push_cast; ring⟩
-- END READER double_return

/-- For scales one and square root of two, there is no positive common return time. -/
-- BEGIN READER no_common_return
theorem no_common_return {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {s : ℝ} (hs : 0 < s) :
    ¬ (rotate 1 s z = z ∧ rotate (Real.sqrt 2) s w = w) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k, hk⟩ := (return_iff one_pos s hz).mp h₁
  obtain ⟨l, hl⟩ := (return_iff (by positivity) s hw).mp h₂
  have hn : (l : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hl
    exact hs.ne' hl
  apply irrational_sqrt_two.ne_rational k l
  apply (eq_div_iff hn).mpr
  apply mul_right_cancel₀ Real.pi_ne_zero
  linear_combination hk - hl
-- END READER no_common_return

end RicciFlow.Geometry.CigarPeriods
