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

/-! # A closest point on one branch of a flying wing

These are real-variable consequences of the comparison and convexity
hypotheses stated on the page. The geometric input, including the existence
of calibrated rays and strict local comparison, is separate.
-/

namespace RicciFlow.Geometry.WingRight

-- BEGIN READER acute
theorem acute {r s m c a d : ℝ} (hr : 0 < r) (hs : 0 < s) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hdist : r ≤ d + a)
    (he : a ≤ m) (hcmp : 2 * r * s * c = r ^ 2 + s ^ 2 - d ^ 2) :
    c ≤ s / (2 * r) + m / s := by
  have u : r ^ 2 - d ^ 2 ≤ 2 * r * m := by
    rcases le_total r d with h | h
    · nlinarith [mul_nonneg hr.le hm]
    · have w := mul_le_mul_of_nonneg_right
        (show r - d ≤ m by linarith) (show 0 ≤ r + d by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h hm]
  field_simp
  linarith
-- END READER acute

-- BEGIN READER support
theorem support {a c z : ℝ}
    (h : ∀ t : ℝ, 0 < t → (t - z) ^ 2 ≤ t ^ 2 + a ^ 2 - 2 * t * a * c) :
    a * c ≤ z := by
  by_contra! hn
  let T := (a ^ 2 + 1) / (2 * (a * c - z))
  have ht : 0 < T := div_pos (by positivity) (by linarith)
  have e : T * (2 * (a * c - z)) = a ^ 2 + 1 :=
    div_mul_cancel₀ _ (by linarith)
  nlinarith [h T ht, sq_nonneg z]
-- END READER support

-- BEGIN READER decrease
theorem decrease (b : ℝ → ℝ)
    (chord : ∀ x y z : ℝ, 0 ≤ x → x < y → y < z →
      (b y - b x) * (z - x) ≤ (b z - b x) * (y - x))
    (growth : ∀ m : ℝ, 0 < m → ∀ C S : ℝ, ∃ z : ℝ, S < z ∧ b z < m * z + C)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : b y ≤ b x := by
  by_contra! h
  let m := (b y - b x) / (y - x)
  have hm : 0 < m := div_pos (sub_pos.mpr h) (sub_pos.mpr hxy)
  obtain ⟨z, hz, hb⟩ := growth m hm (b x - m * x) y
  have he : b y - b x = m * (y - x) :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')).symm
  have hh := chord x y z hx hxy hz
  rw [he] at hh
  have hw : m * (z - x) ≤ b z - b x := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hxy)
    linarith
  linarith
-- END READER decrease

-- BEGIN READER perpendicular
theorem perpendicular {h c : ℝ} (hh : 0 < h) (hp : h * c ≤ 0)
    (hn : h * (-c) ≤ 0) : c = 0 := by
  apply (mul_eq_zero.mp (show h * c = 0 by linarith)).resolve_left hh.ne'
-- END READER perpendicular

-- BEGIN READER square
theorem square {a d h c : ℝ} (ha : 0 < a)
    (forward : ∀ t : ℝ, 0 < t → (t + a) ^ 2 ≤ t ^ 2 + d ^ 2 - 2 * t * d * c)
    (back : h ^ 2 ≤ a ^ 2 + d ^ 2 + 2 * a * d * c) :
    a ^ 2 + h ^ 2 ≤ d ^ 2 := by
  have hh : d * c ≤ -a := support fun t ht => by
    rw [sub_neg_eq_add]
    exact forward t ht
  nlinarith [mul_le_mul_of_nonneg_left hh ha.le]
-- END READER square

-- BEGIN READER closest
theorem closest (b d : ℝ → ℝ) (T : ℝ) (hb : b 0 = 0) (hd : d 0 = T)
    (bound : ∀ s : ℝ, 0 ≤ s → T - d s ≤ b s)
    (mono : ∀ x y : ℝ, 0 ≤ x → x < y → b y ≤ b x)
    (noFlat : ∀ y : ℝ, 0 < y → ∃ x : ℝ, 0 < x ∧ x < y ∧ b x ≠ b 0)
    {s : ℝ} (hs : 0 < s) : d 0 < d s := by
  obtain ⟨x, hx, hxs, hn⟩ := noFlat s hs
  have hw := lt_of_le_of_ne (mono 0 x le_rfl hx) hn
  linarith [bound s hs.le, mono x s hx.le hxs]
-- END READER closest

end RicciFlow.Geometry.WingRight
