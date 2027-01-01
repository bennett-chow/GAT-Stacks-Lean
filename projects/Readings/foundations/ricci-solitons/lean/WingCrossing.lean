/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Comparing two distinguished curves before the rotation is known

These real inequalities take distances, speeds, areas and first variations
as hypotheses. They do not construct a steady soliton or a limit.
-/

namespace RicciFlow.Geometry.WingCrossing

-- BEGIN READER obtuse
theorem obtuse {r t a c d : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hl : r ^ 2 + t ^ 2 + 2 * c * r * t ≤ d ^ 2)
    (hd : 0 ≤ d) (hu : d ≤ r + a) :
    c * t ≤ a := by
  have h : (c * t) ^ 2 ≤ t ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have he : (r + c * t) ^ 2 ≤ (r + a) ^ 2 := by
    nlinarith [pow_le_pow_left₀ hd hu 2]
  by_contra! hn
  nlinarith [mul_pos (by linarith : 0 < c * t - a)
    (by linarith : 0 < r + c * t + (r + a))]
-- END READER obtuse

-- BEGIN READER tie
theorem tie {x y d u v h : ℝ} (hxy : x ≤ y) (huv : u < v) (hh : 0 < h)
    (hx : d - x ≤ u * h) (hy : v * h ≤ d - y) : False := by
  linarith [mul_lt_mul_of_pos_right huv hh]
-- END READER tie

-- BEGIN READER rayleigh
theorem rayleigh {a b c x y z r : ℝ} (hs : x + y + z = 1)
    (hr : r = a * x + b * y + c * z) :
    a ^ 2 * x + b ^ 2 * y + c ^ 2 * z - r ^ 2 =
      x * y * (a - b) ^ 2 + y * z * (b - c) ^ 2 + z * x * (c - a) ^ 2 := by
  rw [hr]
  linear_combination -(a ^ 2 * x + b ^ 2 * y + c ^ 2 * z) * hs
-- END READER rayleigh

-- BEGIN READER shadow
theorem shadow {H D L r t s u v : ℝ} (hD : H ≤ 2 * D) (hL : 16 * L ≤ H)
    (hp : 0 < L) (hr : 8 * r ≤ H) (ht : t ≤ D + H + r)
    (hs : D - L / 2 ≤ s) (hu : 0 ≤ u) (hj : s * v ≤ t * u) :
    v ≤ 4 * u := by
  have h : t ≤ 4 * s := by linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
  linarith [mul_le_mul_of_nonneg_right h hu]
-- END READER shadow

-- BEGIN READER radius
theorem radius {a H L r V : ℝ} (hL : 64 * L < H)
    (hr : r = min a (H / 8)) (hp : 0 < r)
    (hl : r ^ 2 ≤ V) (hu : V ≤ 8 * r * L) : a ≤ 8 * L := by
  have h : r ≤ 8 * L := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  by_contra! he
  exact (not_lt_of_ge h) (by rw [hr]; exact lt_min he (by linarith))
-- END READER radius

-- BEGIN READER reciprocal
theorem reciprocal {L H v w B c : ℝ} (hL : 0 < L) (hH : 0 < H)
    (hc : 0 < c) (hB : 0 ≤ B) (hv : v * H ^ 2 ≤ B * L)
    (hw : c ≤ w * L) :
    -(B / c) * w / H ^ 2 ≤ -v / L ^ 2 := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hB hL.le),
    mul_le_mul_of_nonneg_left hv hc.le]
-- END READER reciprocal

-- BEGIN READER length
theorem length {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 1 / a - c ≤ 1 / b) (hc : 2 * c * a < 1) : b < 2 * a := by
  field_simp at h
  nlinarith [mul_lt_mul_of_pos_right hc hb]
-- END READER length

-- BEGIN READER annulus
theorem annulus {L K B D A : ℝ} (h : ∀ r : ℝ, A ≤ r → (r - B) * L ≤ (r + D) * K) :
    L ≤ K := by
  by_contra! he
  have hp : 0 < L - K := by linarith
  let r := max A ((B * L + D * K + 1) / (L - K))
  have hr : A ≤ r := le_max_left _ _
  have ha : (B * L + D * K + 1) / (L - K) ≤ r := le_max_right _ _
  linarith [(div_le_iff₀ hp).mp ha, h r hr]
-- END READER annulus

-- BEGIN READER cylinder
theorem cylinder (a u p : ℝ) :
    2 * p ^ 2 * ((2 * u) ^ 2 * a - p ^ 2 * a ^ 3 / 3) -
      2 * p ^ 2 * (u ^ 2 * a - p ^ 2 * a ^ 3 / 3) = 6 * p ^ 2 * u ^ 2 * a := by
  ring
-- END READER cylinder

-- BEGIN READER harnack
theorem harnack {r v t : ℝ} (ht : 0 < t) :
    v * r ≤ (r + v * t) ^ 2 / (4 * t) ∧
    (r = v * t → v * r = (r + v * t) ^ 2 / (4 * t)) := by
  have hp : 0 < 4 * t := by positivity
  rw [le_div_iff₀ hp]
  constructor
  · linarith [sq_nonneg (r - v * t)]
  intro h
  rw [eq_div_iff hp.ne', h]
  ring
-- END READER harnack

end RicciFlow.Geometry.WingCrossing
