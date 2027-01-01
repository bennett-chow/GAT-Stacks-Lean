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

/-! # Opposite geodesic loops near the flat part of a flying wing

These comparisons support a written argument. The heat representation, loop
variation, smooth pointed convergence and soliton geometry are separate inputs.
-/

namespace RicciFlow.Geometry.WingReturn

-- BEGIN READER average
theorem average {Ω : Type*} (I : (Ω → ℝ) → ℝ) (m : ℝ)
    (hm : ∀ a : ℝ, 0 ≤ a → a ≤ 2 → I (fun _ => a) = a * m)
    (hI : ∀ f g : Ω → ℝ, (∀ z, 0 ≤ f z) → (∀ z, f z ≤ g z) →
      (∀ z, g z ≤ 2) → I f ≤ I g)
    (k : Ω → ℝ) {d : ℝ} (hd : 0 ≤ d) (he : d ≤ 1)
    (hk : ∀ z, |k z - 1| ≤ d) :
    (1 - d) * m ≤ I k ∧ I k ≤ (1 + d) * m := by
  have hl (z : Ω) : 1 - d ≤ k z := by linarith [(abs_le.mp (hk z)).1]
  have hu (z : Ω) : k z ≤ 1 + d := by linarith [(abs_le.mp (hk z)).2]
  constructor
  · rw [← hm (1 - d) (by linarith) (by linarith)]
    exact hI _ _ (fun _ => by linarith) hl (fun z => by linarith [hu z])
  · rw [← hm (1 + d) (by linarith) (by linarith)]
    exact hI _ _ (fun z => by linarith [hl z]) hu (fun _ => by linarith)
-- END READER average

-- BEGIN READER stationary
theorem stationary {x y : ℝ}
    (h : ∀ d : ℝ, 0 < d → d < 1 → ∃ m : ℝ,
      ((1 - d) * m ≤ x ∧ x ≤ (1 + d) * m) ∧
      ((1 - d) * m ≤ y ∧ y ≤ (1 + d) * m)) : x = y := by
  by_contra hn
  have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hb : 0 < |x + y| + 1 := by positivity
  let d := min (1 / 2 : ℝ) (|x - y| / (|x + y| + 1))
  have hd : 0 < d := lt_min (by norm_num) (div_pos hp hb)
  have he : d < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu : d * (|x + y| + 1) ≤ |x - y| :=
    (le_div_iff₀ hb).mp (min_le_right _ _)
  obtain ⟨m, ⟨a, b⟩, c, e⟩ := h d hd he
  have hs : |x - y| ≤ d * (x + y) := by
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1 - d),
        mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1 + d)]
    · linarith only [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1 - d),
        mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 1 + d)]
  linarith only [hs, hd, hu, mul_le_mul_of_nonneg_left (le_abs_self (x + y)) hd.le]
-- END READER stationary

-- BEGIN READER polar
theorem polar {E : Type*} [Add E] (B C : E → E → ℝ)
    (b : ∀ x y, B (x + y) (x + y) = B x x + 2 * B x y + B y y)
    (c : ∀ x y, C (x + y) (x + y) = C x x + 2 * C x y + C y y)
    (h : ∀ x, B x x = C x x) : B = C := by
  funext x y
  linarith only [h (x + y), h x, h y, b x y, c x y]
-- END READER polar

-- BEGIN READER reverse
theorem reverse {E : Type*} (B : E → E → ℝ) (P Q : E → E)
    (hs : ∀ u v, B u v = B v u)
    (hP : ∀ u v, B (P u) (P v) = B u v)
    (hi : ∀ u, P (Q u) = u) (u v : E) :
    B (P u) v - B (Q u) v + (B (P v) u - B (Q v) u) = 0 := by
  have a := hP u (Q v)
  have b := hP v (Q u)
  rw [hi, hs u (Q v)] at a
  rw [hi, hs v (Q u)] at b
  linarith
-- END READER reverse

-- BEGIN READER cancellation
theorem cancellation {a b c d p q r s ε : ℝ}
    (hh : a - b + (c - d) = 0) (hp : |p - q| ≤ ε) (hr : |r - s| ≤ ε) :
    |(a + p) - (b + q) + ((c + r) - (d + s))| ≤ 2 * ε := by
  rw [abs_le] at *
  constructor <;> linarith
-- END READER cancellation

-- BEGIN READER cigar
theorem cigar {w t σ : ℝ} (hw : 1 - w ^ 2 = σ / 4) (hp : w + t ≠ 0) :
    (w * (1 + w * t) / (w + t)) ^ 2 - 1 =
      -(σ / 4) * t * (2 * w + (1 + w ^ 2) * t) / (w + t) ^ 2 := by
  rw [← hw]
  field_simp
  ring
-- END READER cigar

-- BEGIN READER quadratic
theorem quadratic {σ t C u v : ℝ} (hσ : 0 ≤ σ) (ht : |t| ≤ C * σ)
    (hu : |u| ≤ 3) (hv : 1 / 2 ≤ v) :
    |-(σ / 4) * t * u / v ^ 2| ≤ 3 * C * σ ^ 2 := by
  have hp : 0 < v := by linarith
  have hv' : 1 / 4 ≤ v ^ 2 := by nlinarith
  have hc : 0 ≤ C * σ := (abs_nonneg _).trans ht
  rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ σ / 4),
    abs_of_nonneg (by positivity : 0 ≤ v ^ 2)]
  apply (div_le_iff₀ (by positivity : 0 < v ^ 2)).mpr
  have h := mul_le_mul ht hu (abs_nonneg _) hc
  linarith only [mul_le_mul_of_nonneg_left h hσ,
    mul_le_mul_of_nonneg_left hv' (mul_nonneg hc hσ)]
-- END READER quadratic

-- BEGIN READER drift
theorem drift {r v q : ℝ} (hr : 16 ≤ r) (hv : 1 ≤ v) (hq : q ≤ 4) :
    2 * q / r ^ 3 - v / r ^ 2 ≤ -(1 / (2 * r ^ 2)) := by
  have hp : 0 < r := by linarith
  field_simp
  nlinarith
-- END READER drift

-- BEGIN READER control
theorem control {r H C w : ℝ} (hr : 0 < r) (hh : r ≤ 2 * H)
    (hc : 0 ≤ C) (hw : w ≤ C / H ^ 2) :
    w ≤ 8 * C * (1 / (2 * r ^ 2)) := by
  have hp : 0 < H := by linarith
  apply hw.trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : r ^ 2 ≤ 4 * H ^ 2) hc]
-- END READER control

-- BEGIN READER witness
theorem witness {a b c e : ℝ} (hc : 0 < c) (he : 2 * e < c)
    (ha : c ≤ a) (hb : a ≤ b + e) : 0 < b := by
  linarith
-- END READER witness

end RicciFlow.Geometry.WingReturn
