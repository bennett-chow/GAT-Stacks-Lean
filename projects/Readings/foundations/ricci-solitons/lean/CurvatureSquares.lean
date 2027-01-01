/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # A sum of squares for the Anderson–Chow inequality

Work in an orthonormal eigenframe of H in dimension three. The x,y,z are
eigenvalues of H. The a,b,c are diagonal entries of Ricci in that same frame,
and u,v,w its three off-diagonal entries. Simultaneous diagonalizability
is unnecessary. Allow any curvature signs.
-/

namespace RicciFlow.Geometry.CurvatureSquares

/-- Cyclic squared differences, i.e. three times the trace-free norm squared. -/
def spread (x y z : ℝ) : ℝ := (y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2

/-- The squared norm of H. -/
def size (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2

/-- Three paired products are the diagonal entries of the cofactor matrix.
This is the contraction with the curvature operator applied to H,
after the three sectional curvatures are written using Ricci. -/
def pair (a b c i j k : ℝ) : ℝ :=
  (a + b + c) * (i + j + k) - 2 * (a * i + b * j + c * k)

/-- The Anderson–Chow remainder in these coordinates. -/
def remainder (a b c u v w x y z : ℝ) : ℝ :=
  (size a b c + 2 * size u v w) * size x y z -
    (a + b + c) * pair a b c (y * z) (z * x) (x * y)

-- BEGIN READER contraction
theorem contraction (a b c x y z : ℝ) :
    pair a b c (y * z) (z * x) (x * y) =
      2 * (((a + b + c) / 2 - a) * y * z +
        ((a + b + c) / 2 - b) * z * x + ((a + b + c) / 2 - c) * x * y) := by
  unfold pair
  ring
-- END READER contraction

-- BEGIN READER complete_square
theorem complete_square (a b c i j k n e : ℝ) :
    3 * n * ((size a b c + e) * n - (a + b + c) * pair a b c i j k) =
      spread (n * a + (a + b + c) * i) (n * b + (a + b + c) * j)
        (n * c + (a + b + c) * k) + 3 * n ^ 2 * e +
      (a + b + c) ^ 2 * (n ^ 2 - n * (i + j + k) - spread i j k) := by
  unfold size spread pair
  ring
-- END READER complete_square

/-- The three final squares vanish on both the round and cylinder patterns. -/
def defect (x y z : ℝ) : ℝ :=
  ((y - z) * (y + z - x)) ^ 2 + ((z - x) * (z + x - y)) ^ 2 +
    ((x - y) * (x + y - z)) ^ 2

-- BEGIN READER cofactor
theorem cofactor (x y z : ℝ) :
    (size x y z) ^ 2 - size x y z * (y * z + z * x + x * y) -
      spread (y * z) (z * x) (x * y) = defect x y z / 2 := by
  unfold size spread defect
  ring
-- END READER cofactor

-- BEGIN READER squares
theorem squares (a b c u v w x y z : ℝ) :
    let n := size x y z
    let r := a + b + c
    3 * n * remainder a b c u v w x y z =
      spread (n * a + r * (y * z)) (n * b + r * (z * x)) (n * c + r * (x * y)) +
        3 * n ^ 2 * (2 * size u v w) + r ^ 2 * (defect x y z / 2) := by
  dsimp only [remainder]
  rw [complete_square, cofactor]
-- END READER squares

private theorem size_pos_or_zero (x y z : ℝ) :
    0 < size x y z ∨ (x = 0 ∧ y = 0 ∧ z = 0) := by
  unfold size
  by_cases h : 0 < x ^ 2 + y ^ 2 + z ^ 2
  · exact .inl h
  · right
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

-- BEGIN READER anderson_chow
theorem anderson_chow (a b c u v w x y z : ℝ) :
    0 ≤ remainder a b c u v w x y z := by
  rcases size_pos_or_zero x y z with hn | ⟨rfl, rfl, rfl⟩
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 3 * size x y z by positivity)
    rw [squares]
    unfold spread size defect
    positivity
  · simp [remainder, pair, size]
-- END READER anderson_chow

private theorem first_entry {a b c x y z r n : ℝ}
    (hn : 0 < n) (hs : n = size x y z) (hr : r = a + b + c)
    (hu : n * a + r * (y * z) = n * b + r * (z * x))
    (hv : n * a + r * (y * z) = n * c + r * (x * y))
    (hxy : r * ((x - y) * (x + y - z)) = 0)
    (hxz : r * ((x - z) * (x + z - y)) = 0) :
    (x + y + z) * a = r * x := by
  apply mul_left_cancel₀ (show 3 * n ≠ 0 by positivity)
  unfold size at hs
  linear_combination
    (x + y + z) * hu + (x + y + z) * hv - n * (x + y + z) * hr +
    (2 * z - x - y) * hxy + (2 * y - x - z) * hxz + r * (y + z - 2 * x) * hs

private theorem zeros {x y z : ℝ} (h : size x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  (size_pos_or_zero x y z).resolve_left (not_lt.mpr h.le)

private theorem parts {A B C n u v w r x y z : ℝ}
    (eq : spread A B C + 3 * n ^ 2 * (2 * size u v w) + r ^ 2 * (defect x y z / 2) = 0)
    (hn : 0 < n) :
    (u = 0 ∧ v = 0 ∧ w = 0) ∧ A = B ∧ A = C ∧ r ^ 2 * (defect x y z / 2) = 0 := by
  have tr : 0 ≤ spread A B C := by unfold spread; positivity
  have off : 0 ≤ 3 * n ^ 2 * (2 * size u v w) := by unfold size; positivity
  have de : 0 ≤ r ^ 2 * (defect x y z / 2) := by unfold defect; positivity
  have he : 3 * n ^ 2 * (2 * size u v w) = 0 := by linarith
  have hz : size u v w = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))).resolve_left
      (by norm_num)
  have h₁ : spread A B C = 0 := by linarith
  obtain ⟨_, hca, hab⟩ := zeros (x := B - C) (y := C - A) (z := A - B) h₁
  exact ⟨zeros hz, sub_eq_zero.mp hab, (sub_eq_zero.mp hca).symm, by linarith⟩

private theorem three_relations {x y z r : ℝ} (h : r ^ 2 * (defect x y z / 2) = 0) :
    r * ((x - y) * (x + y - z)) = 0 ∧ r * ((y - z) * (y + z - x)) = 0 ∧
    r * ((x - z) * (x + z - y)) = 0 := by
  rcases mul_eq_zero.mp h with hr | hd
  · simp [show r = 0 by nlinarith]
  have hz : defect x y z = 0 := by linarith
  obtain ⟨hyz, hzx, hxy⟩ := zeros (x := (y - z) * (y + z - x))
    (y := (z - x) * (z + x - y)) (z := (x - y) * (x + y - z)) hz
  have hxz : (x - z) * (x + z - y) = 0 := by linear_combination -hzx
  simp [hxy, hyz, hxz]

-- BEGIN READER equality
theorem equality {a b c u v w x y z : ℝ} (h : remainder a b c u v w x y z = 0) :
    let r := a + b + c
    let t := x + y + z
    t * a = r * x ∧ t * b = r * y ∧ t * c = r * z ∧
    t * u = 0 ∧ t * v = 0 ∧ t * w = 0 := by
  rcases size_pos_or_zero x y z with hn | ⟨rfl, rfl, rfl⟩
  case inr => simp
  let n := size x y z
  let r := a + b + c
  let A := n * a + r * (y * z)
  let B := n * b + r * (z * x)
  let C := n * c + r * (x * y)
  have eq : spread A B C + 3 * n ^ 2 * (2 * size u v w) +
      r ^ 2 * (defect x y z / 2) = 0 := by
    rw [← squares, h, mul_zero]
  obtain ⟨hu, hab, hac, hd⟩ := parts eq hn
  obtain ⟨hxy, hyz, hxz⟩ := three_relations hd
  have ha : (x + y + z) * a = r * x :=
    first_entry hn rfl rfl hab hac hxy hxz
  have hb : (y + z + x) * b = r * y :=
    first_entry (n := n) (c := a) (b := c) hn (by unfold n size; ring) (by unfold r; ring)
      (hab.symm.trans hac) hab.symm hyz (by linear_combination -hxy)
  obtain ⟨rfl, rfl, rfl⟩ := hu
  dsimp only
  unfold r at ha hb
  exact ⟨ha, by linarith, by linarith, mul_zero _, mul_zero _, mul_zero _⟩
-- END READER equality

end RicciFlow.Geometry.CurvatureSquares
