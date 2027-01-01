/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # A zero plane versus a zero direction in dimension three

Use an orthonormal frame and list the sectional curvatures in planes
23, 31, 12. The triples below are frame coordinates. The application
to a product and the Heisenberg soliton uses the geometric calculations
in the course to supply these entries.
-/

open Real

namespace RicciFlow.Geometry.SolitonPlanes

/-- The curvature quadratic form on the three coordinates of a unit bivector. -/
def value (a b c x y z : ℝ) : ℝ := a * x ^ 2 + b * y ^ 2 + c * z ^ 2

-- BEGIN READER minors
theorem minors {a b c d e f : ℝ}
    (h₁ : a ^ 2 + b ^ 2 + c ^ 2 = 1) (h₂ : d ^ 2 + e ^ 2 + f ^ 2 = 1)
    (h₀ : a * d + b * e + c * f = 0) :
    (b * f - c * e) ^ 2 + (c * d - a * f) ^ 2 + (a * e - b * d) ^ 2 = 1 := by
  linear_combination (d ^ 2 + e ^ 2 + f ^ 2) * h₁ + h₂ - (a * d + b * e + c * f) * h₀
-- END READER minors

-- BEGIN READER normal
theorem normal {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (a b c : ℝ) :
    value a b c x y z + value (b + c) (a + c) (a + b) x y z = a + b + c := by
  unfold value
  linear_combination (a + b + c) * h
-- END READER normal

-- BEGIN READER nonnegative
theorem nonnegative {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    value a b c x y z = 0 ↔ a * x = 0 ∧ b * y = 0 ∧ c * z = 0 := by
  unfold value
  constructor
  · intro h
    have h1 := mul_nonneg ha (sq_nonneg x)
    have h2 := mul_nonneg hb (sq_nonneg y)
    have h3 := mul_nonneg hc (sq_nonneg z)
    have kill : ∀ u v : ℝ, u * v ^ 2 = 0 → u * v = 0 := by
      intro u v h0
      rcases mul_eq_zero.mp h0 with hu | hv
      · simp [hu]
      · simp [sq_eq_zero_iff.mp hv]
    exact ⟨kill a x (by linarith), kill b y (by linarith), kill c z (by linarith)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    linear_combination x * h₁ + y * h₂ + z * h₃
-- END READER nonnegative

-- BEGIN READER product
theorem product {r : ℝ} (hr : 0 < r) (x y z : ℝ) :
    value 0 0 r x y z = 0 ↔ z = 0 := by
  rw [nonnegative le_rfl le_rfl hr.le]
  simp [hr.ne']
-- END READER product

-- BEGIN READER nil_value
theorem nil_value {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    value (1 / 4) (1 / 4) (-3 / 4) x y z = 1 / 4 - z ^ 2 := by
  unfold value
  linear_combination h / 4
-- END READER nil_value

-- BEGIN READER nil_zero
theorem nil_zero {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    value (1 / 4) (1 / 4) (-3 / 4) x y z = 0 ↔ z = 1 / 2 ∨ z = -1 / 2 := by
  rw [nil_value h, ← sub_eq_zero (a := z) (b := 1 / 2),
    ← sub_eq_zero (a := z) (b := -1 / 2), ← mul_eq_zero]
  constructor <;> intro he <;> linarith
-- END READER nil_zero

-- BEGIN READER rotate
theorem rotate (t r : ℝ) :
    value 0 0 r 0 (-sin t) (cos t) = r * cos t ^ 2 ∧
      value (1 / 4) (1 / 4) (-3 / 4) 0 (-sin t) (cos t) = 1 / 4 - cos t ^ 2 := by
  exact ⟨by simp [value], nil_value (by simp)⟩
-- END READER rotate

-- BEGIN READER special
theorem special (r : ℝ) :
    value (1 / 4) (1 / 4) (-3 / 4) 0 (-sin (π / 3)) (cos (π / 3)) = 0 ∧
      value 0 0 r 0 (-sin (π / 3)) (cos (π / 3)) = r / 4 := by
  rw [(rotate (π / 3) r).2, (rotate (π / 3) r).1, cos_pi_div_three]
  constructor <;> ring
-- END READER special

-- BEGIN READER no_nullity
theorem no_nullity {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (-(1 / 2) * x) ^ 2 + (-(1 / 2) * y) ^ 2 + ((1 / 2) * z) ^ 2 = 1 / 4 := by
  linear_combination h / 4
-- END READER no_nullity

end RicciFlow.Geometry.SolitonPlanes
