/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval

/-! # Elementary steps for the least-mass fillings of the torus wire

Source: Geometric Measure Theory, Chapter 8, §3, "All least-mass fillings of the torus wire"
(`threetheorems/geometric-measure-theory/torus-count.html`, sections `#count`, `#minimum`,
`#equality`, `#height`, `#several`, `#exercise`).

In the unit flat three-torus, `γ` is the counterclockwise horizontal circle of radius
`0 < r < 1/2` at height zero. It bounds the disk `D` of area `a = π r²` and the punctured
torus `P` of area `1 - a`. Projecting a filling `S` vertically gives a signed sheet count
`m = 1_D + j` with one integer `j` (the jump argument of the page, not proved here). This file
proves the finite-dimensional and arithmetic steps that turn that count into the answer.

* Projected-area factor (`#count`). For an orthonormal pair `v, w` in `ℝ³`, the factor
  `b = (dx ∧ dy)(v, w) = v₀ w₁ - v₁ w₀` is the third (vertical) component of `v × w`; the
  cross product has squared length one (Lagrange identity), so `b² ≤ 1`, and `b² = 1` exactly
  when `v₂ = w₂ = 0`, i.e. the plane is horizontal.
* One turn (`#minimum`). For every real `a` and integer `j`,
  `min {a, 1 - a} ≤ a |1 + j| + (1 - a) |j|`, with the explicit forms `a + j` for `j ≥ 0` and
  `(1 - a) + (-1 - j)` for `j ≤ -1`. The integers attaining `min {a, 1 - a}` are exactly `0`
  when `a < 1/2`, exactly `-1` when `a > 1/2`, and exactly `0` and `-1` when `a = 1/2`.
* Several turns (`#several`). For `p : ℕ`, `p min {a, 1 - a} ≤ a |p + j| + (1 - a) |j|`;
  at `j = -i` with `0 ≤ i ≤ p` the value is `a p + (1 - 2a) i`; for `j > 0` the value is
  strictly larger than `a p` (its value at `0`) and for `j < -p` strictly larger than
  `(1 - a) p` (its value at `-p`); the minimizing integers are
  exactly `0` for `a < 1/2`, exactly `-p` for `a > 1/2`, and exactly the `p + 1` integers of
  `[-p, 0]` for `a = 1/2`.
* Real weights (`#exercise`). For real `j` the same lower bound holds; on `[-1, 0]` the
  function equals `a + (2a - 1) j`; at `a = 1/2` its real minimizers are exactly `[-1, 0]`.
* Height test (`#height`). `w(z) = 1 - cos (2πz)` is nonnegative, `1`-periodic, and vanishes
  exactly at the integers.

The geometric measure theory around these steps (the area formula, the jump, constancy on the
torus and the identification of the minimizing currents) is not proved here. In particular the
statements hold for every real `a`; the page uses them for `a = π r² ∈ (0, 1)`.
-/

namespace RicciFlow.MeasureTheory.TorusWireCountMinimum

open Matrix

/-! ### The projected-area factor -/

/-- The vertical component of the cross product `v × w` is the signed projected area factor
`b = (dx ∧ dy)(v, w) = v₀ w₁ - v₁ w₀`, the determinant of the projections of `v` and `w` to the
horizontal plane. Index `2` is the vertical coordinate `z`. -/
theorem crossProduct_apply_two (v w : Fin 3 → ℝ) :
    crossProduct v w 2 = v 0 * w 1 - v 1 * w 0 := by
  rw [cross_apply]
  rfl

/-- For an orthonormal pair `v, w` (`v ⬝ v = w ⬝ w = 1`, `v ⬝ w = 0`) the cross product
`v × w` is a unit vector: by the Lagrange identity its squared length is
`(v ⬝ v)(w ⬝ w) - (v ⬝ w)² = 1`. All three hypotheses are used. -/
theorem dotProduct_cross_self_eq_one {v w : Fin 3 → ℝ} (hv : dotProduct v v = 1)
    (hw : dotProduct w w = 1) (hvw : dotProduct v w = 0) :
    dotProduct (crossProduct v w) (crossProduct v w) = 1 := by
  rw [cross_dot_cross, dotProduct_comm w v, hv, hw, hvw]
  norm_num

/-- Coordinate form of the unit cross product: for an orthonormal pair `v, w` the three
components of `v × w` have squares summing to one. -/
theorem sum_sq_cross_eq_one {v w : Fin 3 → ℝ} (hv : dotProduct v v = 1)
    (hw : dotProduct w w = 1) (hvw : dotProduct v w = 0) :
    (v 1 * w 2 - v 2 * w 1) ^ 2 + (v 2 * w 0 - v 0 * w 2) ^ 2 +
      (v 0 * w 1 - v 1 * w 0) ^ 2 = 1 := by
  have h := dotProduct_cross_self_eq_one hv hw hvw
  rw [vec3_dotProduct, cross_apply] at h
  simp only [cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons] at h
  linear_combination h

/-- The signed projected area factor of an orthonormal pair is at most one in absolute value:
`b² ≤ 1` for `b = v₀ w₁ - v₁ w₀`, i.e. `|b| ≤ 1`. The page uses this as the bound on the
tangential Jacobian of the vertical projection in the area estimate of `#count`; that
identification is not proved here. -/
theorem projectedFactor_sq_le_one {v w : Fin 3 → ℝ} (hv : dotProduct v v = 1)
    (hw : dotProduct w w = 1) (hvw : dotProduct v w = 0) :
    (v 0 * w 1 - v 1 * w 0) ^ 2 ≤ 1 := by
  have h := sum_sq_cross_eq_one hv hw hvw
  nlinarith [sq_nonneg (v 1 * w 2 - v 2 * w 1), sq_nonneg (v 2 * w 0 - v 0 * w 2)]

/-- Equality case of the projected-area bound (`#count`, `#equality`): for an orthonormal pair,
`b² = 1` exactly when both vectors are horizontal (`v₂ = w₂ = 0`). Forward: the other two
components of `v × w` vanish, and `v ⬝ (v × w) = 0` gives `v₂ b = 0`, so `v₂ = 0`; likewise
`w₂ = 0`. Backward: horizontal vectors have `v × w = (0, 0, b)`, a unit vector. -/
theorem projectedFactor_sq_eq_one_iff {v w : Fin 3 → ℝ} (hv : dotProduct v v = 1)
    (hw : dotProduct w w = 1) (hvw : dotProduct v w = 0) :
    (v 0 * w 1 - v 1 * w 0) ^ 2 = 1 ↔ v 2 = 0 ∧ w 2 = 0 := by
  have h := sum_sq_cross_eq_one hv hw hvw
  constructor
  · intro hb
    have h0 : v 1 * w 2 - v 2 * w 1 = 0 := by
      nlinarith [sq_nonneg (v 1 * w 2 - v 2 * w 1), sq_nonneg (v 2 * w 0 - v 0 * w 2)]
    have h1 : v 2 * w 0 - v 0 * w 2 = 0 := by
      nlinarith [sq_nonneg (v 1 * w 2 - v 2 * w 1), sq_nonneg (v 2 * w 0 - v 0 * w 2)]
    have hb0 : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
      intro h'
      rw [h'] at hb
      norm_num at hb
    have hv2 : v 2 * (v 0 * w 1 - v 1 * w 0) = 0 := by
      linear_combination (-(v 0)) * h0 - v 1 * h1
    have hw2 : w 2 * (v 0 * w 1 - v 1 * w 0) = 0 := by
      linear_combination (-(w 0)) * h0 - w 1 * h1
    exact ⟨(mul_eq_zero.mp hv2).resolve_right hb0, (mul_eq_zero.mp hw2).resolve_right hb0⟩
  · rintro ⟨hv2, hw2⟩
    rw [hv2, hw2] at h
    linear_combination h

/-! ### One turn: minimizing over the outside count -/

/-- For outside count `j ≥ 0` the one-turn bound `a |1 + j| + (1 - a) |j|` equals `a + j`
(both counts are nonnegative). No hypothesis on `a` is needed. -/
theorem oneTurn_eq_of_nonneg (a : ℝ) {j : ℤ} (hj : 0 ≤ j) :
    a * |1 + (j : ℝ)| + (1 - a) * |(j : ℝ)| = a + j := by
  have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
  rw [abs_of_nonneg (by linarith), abs_of_nonneg hj']
  ring

/-- For outside count `j ≤ -1` the one-turn bound equals `(1 - a) + (-1 - j)` (both counts are
nonpositive). No hypothesis on `a` is needed. -/
theorem oneTurn_eq_of_le_neg_one (a : ℝ) {j : ℤ} (hj : j ≤ -1) :
    a * |1 + (j : ℝ)| + (1 - a) * |(j : ℝ)| = (1 - a) + (-1 - j) := by
  have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- Integer lower bound of `#minimum`: for every real `a` and integer `j`,
`min {a, 1 - a} ≤ a |1 + j| + (1 - a) |j|`. An integer is either `≥ 0` (value `a + j ≥ a`) or
`≤ -1` (value `(1 - a) + (-1 - j) ≥ 1 - a`). -/
theorem min_le_oneTurn (a : ℝ) (j : ℤ) :
    min a (1 - a) ≤ a * |1 + (j : ℝ)| + (1 - a) * |(j : ℝ)| := by
  rcases le_or_gt 0 j with hj | hj
  · rw [oneTurn_eq_of_nonneg a hj]
    have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [min_le_left a (1 - a)]
  · have hj1 : j ≤ -1 := by omega
    rw [oneTurn_eq_of_le_neg_one a hj1]
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj1
    linarith [min_le_right a (1 - a)]

/-- When the disk is the smaller region (`a < 1/2`), the only integer attaining the minimum
`min {a, 1 - a} = a` is `j = 0`, the disk `[D]` itself. -/
theorem oneTurn_eq_min_iff_of_lt_half {a : ℝ} (ha : a < 1 / 2) (j : ℤ) :
    a * |1 + (j : ℝ)| + (1 - a) * |(j : ℝ)| = min a (1 - a) ↔ j = 0 := by
  rw [min_eq_left (by linarith)]
  constructor
  · intro h
    rcases le_or_gt 0 j with hj | hj
    · rw [oneTurn_eq_of_nonneg a hj] at h
      exact_mod_cast (show (j : ℝ) = 0 by linarith)
    · have hj1 : j ≤ -1 := by omega
      rw [oneTurn_eq_of_le_neg_one a hj1] at h
      have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj1
      linarith
  · rintro rfl
    rw [oneTurn_eq_of_nonneg a le_rfl]
    simp

/-- When the punctured torus is the smaller region (`a > 1/2`), the only integer attaining the
minimum `min {a, 1 - a} = 1 - a` is `j = -1`, the filling `-[P]`. -/
theorem oneTurn_eq_min_iff_of_half_lt {a : ℝ} (ha : 1 / 2 < a) (j : ℤ) :
    a * |1 + (j : ℝ)| + (1 - a) * |(j : ℝ)| = min a (1 - a) ↔ j = -1 := by
  rw [min_eq_right (by linarith)]
  constructor
  · intro h
    rcases le_or_gt 0 j with hj | hj
    · rw [oneTurn_eq_of_nonneg a hj] at h
      have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    · have hj1 : j ≤ -1 := by omega
      rw [oneTurn_eq_of_le_neg_one a hj1] at h
      exact_mod_cast (show (j : ℝ) = -1 by linarith)
  · rintro rfl
    rw [oneTurn_eq_of_le_neg_one a le_rfl]
    push_cast
    ring

/-- At equal areas (`a = 1/2`) exactly the two integers `j = 0` and `j = -1` attain the
minimum `1/2`: both `[D]` and `-[P]` give the least bound, and no other count does. -/
theorem oneTurn_eq_min_iff_of_eq_half {a : ℝ} (ha : a = 1 / 2) (j : ℤ) :
    a * |1 + (j : ℝ)| + (1 - a) * |(j : ℝ)| = min a (1 - a) ↔ j = 0 ∨ j = -1 := by
  subst ha
  rw [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num]
  constructor
  · intro h
    rcases le_or_gt 0 j with hj | hj
    · rw [oneTurn_eq_of_nonneg _ hj] at h
      left
      exact_mod_cast (show (j : ℝ) = 0 by linarith)
    · have hj1 : j ≤ -1 := by omega
      rw [oneTurn_eq_of_le_neg_one _ hj1] at h
      right
      exact_mod_cast (show (j : ℝ) = -1 by linarith)
  · rintro (rfl | rfl)
    · rw [oneTurn_eq_of_nonneg _ le_rfl]
      simp
    · rw [oneTurn_eq_of_le_neg_one _ le_rfl]
      push_cast
      ring

/-! ### Several turns -/

/-- Middle range of the several-turn bound: if `-p ≤ j ≤ 0` then
`a |p + j| + (1 - a) |j| = a p + (1 - 2a)(-j)`. -/
theorem severalTurns_real_of_mem (a : ℝ) {p j : ℝ} (h1 : -p ≤ j) (h0 : j ≤ 0) :
    a * |p + j| + (1 - a) * |j| = a * p + (1 - 2 * a) * (-j) := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos h0]
  ring

/-- Right range of the several-turn bound: if `p ≥ 0` and `j ≥ 0` then the value is
`a p + j`. -/
theorem severalTurns_real_of_nonneg (a : ℝ) {p j : ℝ} (hp : 0 ≤ p) (hj : 0 ≤ j) :
    a * |p + j| + (1 - a) * |j| = a * p + j := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg hj]
  ring

/-- Left range of the several-turn bound: if `p ≥ 0` and `j ≤ -p` then the value is
`-a p - j`. -/
theorem severalTurns_real_of_le (a : ℝ) {p j : ℝ} (hp : 0 ≤ p) (hj : j ≤ -p) :
    a * |p + j| + (1 - a) * |j| = -a * p - j := by
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- Lower bound of `#several`: for every real `a`, every number of turns `p : ℕ` and every
integer `j`, `p min {a, 1 - a} ≤ a |p + j| + (1 - a) |j|`. In the middle range `j = -i`,
`0 ≤ i ≤ p`, the value `a (p - i) + (1 - a) i` is at least `min {a, 1 - a} · p`; outside it the
value is at least the value at the nearer endpoint. -/
theorem min_le_severalTurns (a : ℝ) (p : ℕ) (j : ℤ) :
    (p : ℝ) * min a (1 - a) ≤ a * |(p : ℝ) + j| + (1 - a) * |(j : ℝ)| := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hm1 := min_le_left a (1 - a)
  have hm2 := min_le_right a (1 - a)
  rcases le_or_gt 0 (j : ℝ) with hj | hj
  · rw [severalTurns_real_of_nonneg a hp hj]
    nlinarith
  rcases le_or_gt (-(p : ℝ)) j with hj' | hj'
  · rw [severalTurns_real_of_mem a hj' hj.le]
    nlinarith [mul_le_mul_of_nonneg_right hm1 (show (0 : ℝ) ≤ p + j by linarith),
      mul_le_mul_of_nonneg_right hm2 (show (0 : ℝ) ≤ -j by linarith)]
  · rw [severalTurns_real_of_le a hp hj'.le]
    nlinarith

/-- The affine formula of `#several`: at outside count `j = -i` with `0 ≤ i ≤ p` the bound is
`a (p - i) + (1 - a) i = a p + (1 - 2a) i`, the mass of the horizontal current
`(p - i)[D] - i[P]`. -/
theorem severalTurns_neg_eq (a : ℝ) {p i : ℕ} (hi : i ≤ p) :
    a * |(p : ℝ) + ((-(i : ℤ) : ℤ) : ℝ)| + (1 - a) * |((-(i : ℤ) : ℤ) : ℝ)| =
      a * p + (1 - 2 * a) * i := by
  have hi' : (i : ℝ) ≤ p := by exact_mod_cast hi
  push_cast
  rw [severalTurns_real_of_mem a (by linarith) (by simp)]
  ring

/-- To the right of `[-p, 0]` the several-turn bound strictly exceeds its value `a p` at
`j = 0`: for `j > 0` it equals `a p + j`. -/
theorem severalTurns_lt_of_pos (a : ℝ) (p : ℕ) {j : ℤ} (hj : 0 < j) :
    a * p < a * |(p : ℝ) + j| + (1 - a) * |(j : ℝ)| := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [severalTurns_real_of_nonneg a (Nat.cast_nonneg p) hj'.le]
  linarith

/-- To the left of `[-p, 0]` the several-turn bound strictly exceeds its value `(1 - a) p` at
`j = -p`: for `j < -p` it equals `-a p - j`. -/
theorem severalTurns_lt_of_lt_neg (a : ℝ) {p : ℕ} {j : ℤ} (hj : j < -(p : ℤ)) :
    (1 - a) * p < a * |(p : ℝ) + j| + (1 - a) * |(j : ℝ)| := by
  have hj' : (j : ℝ) < -(p : ℝ) := by exact_mod_cast hj
  rw [severalTurns_real_of_le a (Nat.cast_nonneg p) hj'.le]
  linarith

/-- For `a < 1/2` the only integer attaining the several-turn minimum `p min {a, 1 - a} = p a`
is `j = 0`: the minimizing count is `p` copies of the disk. (For `p = 0` the statement is the
trivial `|j| = 0 ↔ j = 0`.) -/
theorem severalTurns_eq_min_iff_of_lt_half {a : ℝ} (ha : a < 1 / 2) (p : ℕ) (j : ℤ) :
    a * |(p : ℝ) + j| + (1 - a) * |(j : ℝ)| = p * min a (1 - a) ↔ j = 0 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [min_eq_left (by linarith)]
  constructor
  · intro h
    rcases le_or_gt 0 (j : ℝ) with hj | hj
    · rw [severalTurns_real_of_nonneg a hp hj] at h
      exact_mod_cast (show (j : ℝ) = 0 by linarith)
    rcases le_or_gt (-(p : ℝ)) j with hj' | hj'
    · rw [severalTurns_real_of_mem a hj' hj.le] at h
      have h2 : (1 - 2 * a) * (-(j : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact_mod_cast (show (j : ℝ) = 0 by linarith)
    · rw [severalTurns_real_of_le a hp hj'.le] at h
      nlinarith
  · rintro rfl
    rw [severalTurns_real_of_nonneg a hp (by simp)]
    push_cast
    ring

/-- For `a > 1/2` the only integer attaining the several-turn minimum
`p min {a, 1 - a} = p (1 - a)` is `j = -p`: the minimizing count is `p` copies of `-[P]`. -/
theorem severalTurns_eq_min_iff_of_half_lt {a : ℝ} (ha : 1 / 2 < a) (p : ℕ) (j : ℤ) :
    a * |(p : ℝ) + j| + (1 - a) * |(j : ℝ)| = p * min a (1 - a) ↔ j = -(p : ℤ) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [min_eq_right (by linarith)]
  constructor
  · intro h
    rcases le_or_gt 0 (j : ℝ) with hj | hj
    · rw [severalTurns_real_of_nonneg a hp hj] at h
      have hj0 : (j : ℝ) = 0 := by nlinarith
      have hp0 : (p : ℝ) = 0 := by nlinarith
      exact_mod_cast (show (j : ℝ) = -(p : ℝ) by linarith)
    rcases le_or_gt (-(p : ℝ)) j with hj' | hj'
    · rw [severalTurns_real_of_mem a hj' hj.le] at h
      have h2 : (1 - 2 * a) * (-(j : ℝ) - p) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact_mod_cast (show (j : ℝ) = -(p : ℝ) by linarith)
    · rw [severalTurns_real_of_le a hp hj'.le] at h
      linarith
  · rintro rfl
    push_cast
    rw [severalTurns_real_of_mem a le_rfl (by linarith)]
    ring

/-- At equal areas (`a = 1/2`) the integers attaining the several-turn minimum `p / 2` are
exactly those of `[-p, 0]`: every count `j = -i`, `0 ≤ i ≤ p`, gives the minimizing current
`(p - i)[D] - i[P]`, and nothing outside this interval does. -/
theorem severalTurns_eq_min_iff_of_eq_half {a : ℝ} (ha : a = 1 / 2) (p : ℕ) (j : ℤ) :
    a * |(p : ℝ) + j| + (1 - a) * |(j : ℝ)| = p * min a (1 - a) ↔
      j ∈ Finset.Icc (-(p : ℤ)) 0 := by
  subst ha
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, Finset.mem_Icc]
  constructor
  · intro h
    rcases le_or_gt 0 (j : ℝ) with hj | hj
    · rw [severalTurns_real_of_nonneg _ hp hj] at h
      have hj0 : (j : ℝ) = 0 := by linarith
      have hj0' : j = 0 := by exact_mod_cast hj0
      subst hj0'
      exact ⟨by omega, le_rfl⟩
    rcases le_or_gt (-(p : ℝ)) j with hj' | hj'
    · exact ⟨by exact_mod_cast hj', by exact_mod_cast hj.le⟩
    · rw [severalTurns_real_of_le _ hp hj'.le] at h
      linarith
  · rintro ⟨h1, h0⟩
    have h1' : -(p : ℝ) ≤ j := by exact_mod_cast h1
    have h0' : (j : ℝ) ≤ 0 := by exact_mod_cast h0
    rw [severalTurns_real_of_mem _ h1' h0']
    ring

/-- The interval `[-p, 0]` of minimizing counts at the tie contains exactly `p + 1` integers. -/
theorem card_Icc_neg_zero (p : ℕ) : (Finset.Icc (-(p : ℤ)) 0).card = p + 1 := by
  rw [Int.card_Icc]
  omega

/-! ### Real weights (`#exercise`) -/

/-- Real-weight lower bound: for real `a` and real `j`,
`min {a, 1 - a} ≤ a |1 + j| + (1 - a) |j|`. On `[-1, 0]` the value is the combination
`a (1 + j) + (1 - a)(-j)` with nonnegative weights `1 + j` and `-j` summing to one. -/
theorem min_le_realWeight (a j : ℝ) : min a (1 - a) ≤ a * |1 + j| + (1 - a) * |j| := by
  have hm1 := min_le_left a (1 - a)
  have hm2 := min_le_right a (1 - a)
  rcases le_or_gt 0 j with hj | hj
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg hj]
    linarith
  rcases le_or_gt (-1) j with hj' | hj'
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos hj.le]
    nlinarith [mul_le_mul_of_nonneg_right hm1 (show (0 : ℝ) ≤ 1 + j by linarith),
      mul_le_mul_of_nonneg_right hm2 (show (0 : ℝ) ≤ -j by linarith)]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- On `[-1, 0]` the real-weight bound is affine with slope `2a - 1`:
`a |1 + j| + (1 - a) |j| = a + (2a - 1) j`. -/
theorem realWeight_eq_of_mem_Icc (a : ℝ) {j : ℝ} (h1 : -1 ≤ j) (h0 : j ≤ 0) :
    a * |1 + j| + (1 - a) * |j| = a + (2 * a - 1) * j := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos h0]
  ring

/-- At equal areas (`a = 1/2`) the real minimizers of `a |1 + j| + (1 - a) |j|` form the whole
interval `[-1, 0]`, not just its two endpoints: real (non-integral) fillings at the tie
include every convex combination of `[D]` and `-[P]` (the geometric statement is not proved
here). -/
theorem realWeight_eq_min_iff_of_eq_half {a : ℝ} (ha : a = 1 / 2) (j : ℝ) :
    a * |1 + j| + (1 - a) * |j| = min a (1 - a) ↔ j ∈ Set.Icc (-1) 0 := by
  subst ha
  rw [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, Set.mem_Icc]
  constructor
  · intro h
    rcases le_or_gt 0 j with hj | hj
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg hj] at h
      constructor <;> linarith
    rcases le_or_gt (-1) j with hj' | hj'
    · exact ⟨hj', hj.le⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
      linarith
  · rintro ⟨h1, h0⟩
    rw [realWeight_eq_of_mem_Icc _ h1 h0]
    ring

/-! ### The height test (`#height`) -/

/-- The height weight `w(z) = 1 - cos (2πz)` is nonnegative, since `cos ≤ 1`. -/
theorem heightWeight_nonneg (z : ℝ) : 0 ≤ 1 - Real.cos (2 * Real.pi * z) := by
  linarith [Real.cos_le_one (2 * Real.pi * z)]

/-- The height weight is `1`-periodic, so it is a function on the height circle `ℝ/ℤ` of the
flat torus. (The function `z ↦ z²` is not, since `0² ≠ 1²`; that contrast is checked in the
checks file, not proved in this module.) -/
theorem heightWeight_periodic :
    Function.Periodic (fun z : ℝ => 1 - Real.cos (2 * Real.pi * z)) 1 := by
  intro z
  simp only
  rw [show 2 * Real.pi * (z + 1) = 2 * Real.pi * z + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- The height weight vanishes exactly at the integer heights, i.e. exactly at the height of
the wire on the height circle: `1 - cos (2πz) = 0 ↔ z ∈ ℤ` (`Real.cos_eq_one_iff`). -/
theorem heightWeight_eq_zero_iff (z : ℝ) :
    1 - Real.cos (2 * Real.pi * z) = 0 ↔ ∃ n : ℤ, z = n := by
  rw [sub_eq_zero, eq_comm (a := (1 : ℝ)), Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi := Real.pi_pos
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi) * (z - n) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

end RicciFlow.MeasureTheory.TorusWireCountMinimum
