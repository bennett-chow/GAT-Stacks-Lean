/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # What can appear before a flying wing has a marked axis?

Ten elementary implications in the study of small scale limits, compact
cross sections and trajectories near a cigar tip. No theorem here classifies
ancient solutions or constructs a soliton or its pointed limits.
-/

namespace RicciFlow.Geometry.WingOrigins

-- BEGIN READER opposite
theorem opposite {r D d c : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hc : r ^ 2 + D ^ 2 - (2 * r) ^ 2 = 2 * r * D * c)
    (hd : D ≤ (1 + d) * r) (hl : r ≤ D) :
    1 + c ≤ 2 * d := by
  have t : 0 ≤ d := by
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos h hr]
  have u := mul_le_mul_of_nonneg_right (show D - r ≤ d * r by linarith)
    (show 0 ≤ D + 3 * r by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * r * D by positivity)
  nlinarith [mul_nonneg (show 0 ≤ d * r by positivity) (sub_nonneg.mpr hl)]
-- END READER opposite

-- BEGIN READER calibration
theorem calibration {a c : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → t ^ 2 ≤ t ^ 2 + a ^ 2 - 2 * t * a * c) :
    c ≤ 0 := by
  by_contra! hc
  have u := h (a / c) (by positivity)
  rw [show 2 * (a / c) * a * c = 2 * a ^ 2 by field_simp] at u
  nlinarith [sq_pos_of_pos ha]
-- END READER calibration

-- BEGIN READER neck
theorem neck {d e u v l : ℝ} (hd : d ≤ e) (he : e ≤ l + |u - v|)
    (hs : |u - v| ≤ l) : d ≤ 2 * l := by
  linarith
-- END READER neck

-- BEGIN READER pole
theorem pole {a b z : ℝ} (hab : b < a) (hb : 0 < b) (hz : z ^ 2 ≤ 1)
    (hp : a * b = 1) :
    2 * (a ^ 2 - 1 + (1 - b ^ 2) * z ^ 2) / (a - b * z ^ 2) ≤
      2 * (a + b) := by
  have hd : 0 < a - b * z ^ 2 := by nlinarith
  rw [div_le_iff₀ hd]
  have e : 2 * (a + b) * (a - b * z ^ 2) -
      2 * (a ^ 2 - 1 + (1 - b ^ 2) * z ^ 2) =
      2 * (1 + a * b) * (1 - z ^ 2) := by ring
  rw [hp] at e
  linarith
-- END READER pole

-- BEGIN READER slope
theorem slope {s c t : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (ht : t < s) :
    0 < c / s - t / s ^ 2 := by
  apply sub_pos.mpr
  rw [div_lt_div_iff₀ (by positivity) hs]
  nlinarith [mul_lt_mul_of_pos_right ht hs,
    mul_le_mul_of_nonneg_right hc (sq_nonneg s)]
-- END READER slope

-- BEGIN READER crossing
theorem crossing {A R U M l : ℝ} (hl : 0 < l) (hM : 0 < M)
    (hU : 0 < U + (A * M) * (R / M ^ 2)) :
    0 < U / l * M + A * (R / l) := by
  have t : (U + (A * M) * (R / M ^ 2)) * M / l =
      U / l * M + A * (R / l) := by field_simp
  rw [← t]
  positivity
-- END READER crossing

-- BEGIN READER centers
theorem centers {k x y z w : ℝ} (hk : 0 < k)
    (h : (0 : ℝ) ≤ -k * ((x - z) ^ 2 + (y - w) ^ 2)) :
    x = z ∧ y = w := by
  have t : (x - z) ^ 2 + (y - w) ^ 2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hk
    linarith
  constructor
  · nlinarith [sq_nonneg (y - w), sq_nonneg (x - z)]
  · nlinarith [sq_nonneg (y - w), sq_nonneg (x - z)]
-- END READER centers

-- BEGIN READER indexCount
theorem indexCount (l : List ℤ) (h : ∀ a ∈ l, a = 1) (ht : l.sum = 2) :
    l.length = 2 := by
  have aux : ∀ l : List ℤ, (∀ a ∈ l, a = 1) → l.sum = (l.length : ℤ) := by
    intro v
    induction v with
    | nil => simp
    | cons a v ih =>
      intro hv
      have ha := hv a (by simp)
      have hh := ih (fun z hz => hv z (by simp [hz]))
      simp [ha, hh, add_comm]
  rw [aux l h] at ht
  omega
-- END READER indexCount

-- BEGIN READER monitor
theorem monitor {s c : ℝ} (hc : 0 < c) (h : c ^ 2 - s ^ 2 = 1) :
    (-8 * s / c ^ 3) ^ 2 / (4 / c ^ 2) ^ 3 = s ^ 2 ∧
    (2 * s / c * (2 * s * c)) / (4 / c ^ 2) = s ^ 2 * (1 + s ^ 2) := by
  constructor
  · field_simp; ring
  · rw [show 1 + s ^ 2 = c ^ 2 by linarith]
    field_simp; ring
-- END READER monitor

-- BEGIN READER endpoints
theorem endpoints {a b d t : ℝ}
    (ht : 0 < t)
    (h : (t + a - b) ^ 2 ≤ t ^ 2 + d ^ 2) :
    a - b ≤ d ^ 2 / (2 * t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b)]
-- END READER endpoints

end RicciFlow.Geometry.WingOrigins
