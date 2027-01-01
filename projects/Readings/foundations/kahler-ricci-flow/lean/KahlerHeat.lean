/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distance, heat and convergence in the zero first Chern class

The estimates that precede these implications are proved in the book.
All lengths use real Ricci time.
-/

namespace RicciFlow.Geometry.KahlerHeat

/-- Combine the bounds on either side of the heat-kernel variance.
Here d is the norm of the entropy gradient, E the mean squared gradient
on the earlier slice, and K the lower bound on scalar curvature there. -/
-- BEGIN READER variance_squeeze
theorem variance_squeeze {τ V d E m K : ℝ} (hτ : 0 < τ)
    (hl : 2 * τ * d ^ 2 ≤ V) (hu : V ≤ 2 * τ * E)
    (he : E + K ≤ m / (2 * τ)) :
    d ^ 2 ≤ m / (2 * τ) - K := by
  have h : d ^ 2 ≤ E := le_of_mul_le_mul_left (hl.trans hu) (by positivity)
  linarith
-- END READER variance_squeeze

/-- Cancel the common volume scale and entropy using the upper bound
at the first center and the lower bound at the second. -/
-- BEGIN READER compare_balls
theorem compare_balls {Y Z V c U a b D : ℝ} (hc : 0 < c) (hu : 0 < U) (hv : 0 ≤ V)
    (hy : Y ≤ U * Real.exp a * V) (hz : c * Real.exp b * V ≤ Z) (hab : a - D ≤ b) :
    c / U * Real.exp (-D) * Y ≤ Z := by
  calc
    _ ≤ c / U * Real.exp (-D) * (U * Real.exp a * V) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = c * Real.exp (a - D) * V := by
      rw [sub_eq_add_neg, Real.exp_add]
      field_simp
    _ ≤ c * Real.exp b * V :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hc.le) hv
    _ ≤ Z := hz
-- END READER compare_balls

/-- Y and Z are probabilities of the two radius-r balls.
The distance integral bounds both r times the mass outside the first ball
and twice r times the mass inside the distant ball. -/
-- BEGIN READER distant_ball_impossible
theorem distant_ball_impossible {Y Z r L κ : ℝ} (hr : 0 < r) (hk : 0 < κ)
    (hnear : r * (1 - Y) ≤ L) (hlarge : 2 * L < r)
    (hfar : 2 * r * Z ≤ L) (hcompare : κ * Y ≤ Z)
    (hsize : L < r * κ) : False := by
  have hhalf : 1 / 2 < Y := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith
  have hmin := (mul_lt_mul_of_pos_left hhalf hk).trans_le hcompare
  linarith [mul_lt_mul_of_pos_left hmin hr]
-- END READER distant_ball_impossible

/-- Completing the square in Chow's upper scalar curvature estimate. -/
-- BEGIN READER chow_square
theorem chow_square {m : ℝ} (hm : 0 < m) (x : ℝ) :
    2 * x - 2 / m * x ^ 2 ≤ m / 2 := by
  field_simp
  nlinarith [sq_nonneg (2 * x - m)]
-- END READER chow_square

/-- A fixed time for halving the oscillation yields an exponential bound
at every nonnegative real time, including those between successive restarts. -/
-- BEGIN READER halving_decay
theorem halving_decay {a : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hzero : 0 ≤ a 0) (hmono : AntitoneOn a (Set.Ici 0))
    (hstep : ∀ s : ℝ, 0 ≤ s → a (s + l) ≤ a s / 2) {t : ℝ} (ht : 0 ≤ t) :
    a t ≤ 2 * a 0 * Real.exp (-(Real.log 2 / l) * t) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have step (n : ℕ) : a (n * l) ≤ a 0 * Real.exp (-(n : ℝ) * Real.log 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, neg_add, add_mul, Real.exp_add,
        neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      linarith [hstep (n * l) (by positivity)]
  let n := ⌊t / l⌋₊
  have hnt : n * l ≤ t := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg ht hl.le))
  have htn : t / l < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hexp : -(n : ℝ) * Real.log 2 ≤ Real.log 2 + -(Real.log 2 / l) * t := by
    rw [show -(Real.log 2 / l) * t = -Real.log 2 * (t / l) by ring]
    nlinarith [mul_lt_mul_of_pos_left htn hlog]
  calc
    a t ≤ a (n * l) := hmono (Set.mem_Ici.mpr (by positivity)) ht hnt
    _ ≤ _ := step n
    _ ≤ a 0 * Real.exp (Real.log 2 + -(Real.log 2 / l) * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hzero
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
-- END READER halving_decay

end RicciFlow.Geometry.KahlerHeat
