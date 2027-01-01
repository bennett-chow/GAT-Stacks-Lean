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

/-! # Counting lifts on the way to the quadratic curvature estimate

Real inequalities used after applying volume and triangle comparison. The
geometric estimates, covering map and Ricci flow theorem remain written inputs.
-/

namespace RicciFlow.Geometry.WingLift

-- BEGIN READER collapse
theorem collapse {v V b H C w e : ℝ}
    (hw : 0 < w) (he : 0 ≤ e * H)
    (hv : w * b ^ 3 ≤ v) (hV : v ≤ C * V) (hs : C * V < w * (e * H) ^ 3) :
    b < e * H := by
  by_contra! h
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he h 3) hw.le
  linarith
-- END READER collapse

-- BEGIN READER radial
theorem radial {r H s u c : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ H)
    (hc : r ^ 2 + s ^ 2 - u ^ 2 = 2 * r * s * c)
    (hu : H ≤ u) :
    c ≤ s / (2 * r) + (r - H) / s := by
  have t := pow_le_pow_left₀ hh hu 2
  field_simp
  nlinarith [sq_nonneg (r - H)]
-- END READER radial

-- BEGIN READER thin
theorem thin {a b s A B : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (h : A * a < s)
    (hR : 4 * b ^ 2 ≤ B ^ 2 * a ^ 2) :
    2 * A * b < B * s := by
  have t : 2 * b ≤ B * a := by
    by_contra! hn
    nlinarith [mul_pos hB ha, mul_pos (sub_pos.mpr hn) (show 0 < 2 * b + B * a by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left t hA.le, mul_lt_mul_of_pos_left h hB]
-- END READER thin

-- BEGIN READER hinge
theorem hinge {D a b h e : ℝ} (hD : 0 < D)
    (ha' : a ^ 2 ≤ D ^ 2 + 4 * h ^ 2 + 2 * D * e)
    (hb' : b ^ 2 ≤ D ^ 2 + 4 * h ^ 2 + 2 * D * e)
    (hop : 2 * D - e ≤ a + b) :
    D - 2 * e - 2 * h ^ 2 / D ≤ a ∧ a ≤ D + e + 2 * h ^ 2 / D := by
  constructor
  · rw [sub_le_comm, le_div_iff₀ hD]
    nlinarith [sq_nonneg (b - D), mul_le_mul_of_nonneg_left hop hD.le]
  · rw [← sub_le_iff_le_add, sub_le_comm, le_div_iff₀ hD]
    nlinarith [sq_nonneg (a - D)]
-- END READER hinge

-- BEGIN READER descent
theorem descent {a b p q : ℝ}
    (hu : a ^ 2 + b ^ 2 = 1) (ha : 0 ≤ a) (hb : |b| ≤ a)
    (hp : p ≤ -(9 / 10)) (hq : |q| ≤ 1 / 10) :
    a * p + b * q + 1 / 4 < 0 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hh
  have h : 1 / 2 ≤ a := by
    by_contra! hn
    nlinarith [pow_le_pow_left₀ ha hn.le 2]
  have t := mul_le_mul hb hq (abs_nonneg _) ha
  rw [← abs_mul] at t
  nlinarith [le_trans (le_abs_self _) t, mul_le_mul_of_nonneg_left hp ha]
-- END READER descent

-- BEGIN READER margin
theorem margin {d h D b j : ℝ} (hd : d ≤ D - h + h / 16) (hh : 0 < h)
    (hb : b ≤ h / 32) (hj : j * b ≤ h / 32) :
    d + j * (8 * b) + b < D - h / 2 := by
  linarith
-- END READER margin

-- BEGIN READER copies
theorem copies {k h b V w : ℝ}
    (hb : 0 < b) (hk : 0 ≤ k) (hw : 0 < w)
    (hn : h ≤ 32 * k * b) (hv : w * b ^ 3 ≤ V) :
    w / 32 * h * b ^ 2 ≤ k * V := by
  have t := mul_le_mul_of_nonneg_left hn (show 0 ≤ w * b ^ 2 by positivity)
  linarith [mul_le_mul_of_nonneg_left hv hk]
-- END READER copies

-- BEGIN READER packing
theorem packing (l : List (ℝ × ℝ)) (k : ℝ)
    (h : ∀ a ∈ l, k * a.1 ^ 2 ≤ a.2) :
    k * (l.map (fun a => a.1 ^ 2)).sum ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (h a (by simp)) (ih fun z hz => h z (by simp [hz]))
-- END READER packing

-- BEGIN READER volume
theorem volume {w h B V d : ℝ}
    (hw : 0 < w) (hh : 0 < h) (ha : (d * h) ^ 2 ≤ 50 * B)
    (hv : w / 32 * h * B ≤ V) :
    w * d ^ 2 / 1600 * h ^ 3 ≤ V := by
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ w * h by positivity)]
-- END READER volume

-- BEGIN READER scale
theorem scale {R r D C : ℝ}
    (hR : 0 ≤ R) (hr : D / 2 ≤ r) (hD : 0 < D)
    (h : R * r ^ 2 ≤ C) :
    R * D ^ 2 ≤ 4 * C := by
  have t := pow_le_pow_left₀ (show 0 ≤ D / 2 by positivity) hr 2
  linarith [mul_le_mul_of_nonneg_left t hR]
-- END READER scale

end RicciFlow.Geometry.WingLift
