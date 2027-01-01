/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic.FieldSimp

/-! # A smooth periodic penalty on the square complex torus

Use only the first circle. The distance has a cut locus but the
squared sine of the half angle has a smooth lift everywhere.
-/

open Real
open scoped ContDiff

namespace AddCircle

variable {p : ℝ}

/-- Wrap the two coordinates of the plane with the same real period. -/
def squareQuotient (p : ℝ) (y : ℝ × ℝ) : AddCircle p × AddCircle p :=
  (↑y.1, ↑y.2)

/-- One fourth the sum of the second derivatives in the coordinate
directions, evaluated using translations on the two circles. -/
noncomputable def flatLevi (b : AddCircle p × AddCircle p → ℝ)
    (z : AddCircle p × AddCircle p) : ℝ :=
  (deriv (deriv (fun s : ℝ => b (z.1 + ↑s, z.2))) 0 +
    deriv (deriv (fun s : ℝ => b (z.1, z.2 + ↑s))) 0) / 4

/-- The squared chord in the real circle, normalized to have maximum one. -/
noncomputable def chordSq (z y : AddCircle p × AddCircle p) : ℝ :=
  sin (π * dist z.1 y.1 / p) ^ 2

/-- The coefficient in the Levi derivative of the squared chord. -/
noncomputable def chordSqLevi (z y : AddCircle p × AddCircle p) : ℝ :=
  (2 * π / p) ^ 2 / 8 * (1 - 2 * chordSq z y)

/-- All centers have the same curvature bound. -/
theorem abs_chordSqLevi_le (z y : AddCircle p × AddCircle p) :
    |chordSqLevi z y| ≤ (2 * π / p) ^ 2 / 8 := by
  unfold chordSqLevi chordSq
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (2 * π / p) ^ 2 / 8 by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  rw [abs_le]
  constructor <;> linarith [sin_sq_le_one (π * dist z.1 y.1 / p),
    sq_nonneg (sin (π * dist z.1 y.1 / p))]

/-- The global smooth formula also covers the seam and the antipode. -/
theorem chordSq_coe (hp : 0 < p) (x y : ℝ) (a b : AddCircle p) :
    chordSq ((x : AddCircle p), a) ((y : AddCircle p), b) =
      1 / 2 - cos (2 * π / p * (y - x)) / 2 := by
  unfold chordSq
  dsimp only
  rw [sin_sq_eq_half_sub, dist_comm, dist_eq_norm, ← coe_sub, norm_eq]
  let k := round (p⁻¹ * (y - x))
  have h : 2 * (π * |y - x - k * p| / p) =
      |2 * π / p * (y - x) - k * (2 * π)| := by
    rw [show 2 * π / p * (y - x) - k * (2 * π) =
      2 * π / p * (y - x - k * p) by field_simp,
      abs_mul, abs_of_pos (show 0 < 2 * π / p by positivity)]
    ring
  rw [h, cos_abs, cos_sub_int_mul_two_pi]

private theorem second_cosine_penalty (a b d t : ℝ) :
    deriv (deriv (fun s : ℝ => d + t * (1 / 2 - cos (a * (b + s)) / 2))) 0 =
      t * a ^ 2 / 2 * cos (a * b) := by
  have line (s : ℝ) : HasDerivAt (fun r => a * (b + r)) a s := by
    simpa using (((hasDerivAt_id' s).const_add b).const_mul a)
  have first : deriv (fun s : ℝ => d + t * (1 / 2 - cos (a * (b + s)) / 2)) =
      fun s => t * a / 2 * sin (a * (b + s)) := by
    funext s
    have hd := (((line s).cos.div_const 2).const_sub (1 / 2)).const_mul t
    refine Eq.trans (hd.const_add d).deriv ?_
    ring
  rw [first]
  refine Eq.trans (((line 0).sin.const_mul (t * a / 2)).deriv) ?_
  rw [add_zero]
  ring

/-- Every affine multiple of the penalty is smooth on the covering
plane and its Levi coefficient is exactly the scaled chord coefficient. -/
theorem flatLevi_chordSq [hp : Fact (0 < p)] (z : AddCircle p × AddCircle p) (d t : ℝ) :
    ContDiff ℝ ∞ (fun y => d + t * chordSq z (squareQuotient p y)) ∧
      ∀ y, flatLevi (fun w => d + t * chordSq z w) y = t * chordSqLevi z y := by
  rcases z with ⟨z, a⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  constructor
  · have e : (fun y => d + t * chordSq ((x : AddCircle p), a) (squareQuotient p y)) =
        fun y : ℝ × ℝ => d + t * (1 / 2 - cos (2 * π / p * (y.1 - x)) / 2) := by
      funext y
      rw [squareQuotient, chordSq_coe hp.out]
    rw [e]
    fun_prop
  rintro ⟨y, b⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  have horizontal (s : ℝ) : chordSq ((x : AddCircle p), a) ((r : AddCircle p) + ↑s, b) =
      1 / 2 - cos (2 * π / p * (r - x + s)) / 2 := by
    rw [← coe_add, chordSq_coe hp.out, add_sub_right_comm]
  have vertical (s : ℝ) : chordSq ((x : AddCircle p), a) ((r : AddCircle p), b + ↑s) =
      chordSq ((x : AddCircle p), a) ((r : AddCircle p), b) := rfl
  have constant (c : ℝ) : deriv (deriv (fun _ : ℝ => c)) 0 = 0 := by
    have e : deriv (fun _ : ℝ => c) = fun _ => 0 := funext fun s => deriv_const s c
    rw [e, deriv_const]
  unfold flatLevi chordSqLevi
  simp only [horizontal, vertical, constant, second_cosine_penalty, chordSq_coe hp.out]
  ring

end AddCircle
