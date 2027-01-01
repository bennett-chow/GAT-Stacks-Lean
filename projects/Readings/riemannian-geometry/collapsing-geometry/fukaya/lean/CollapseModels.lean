/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Model calculations for collapse

The circumference, lifted angles and horizontal generators below are expressed
in the real coordinates of the displayed covering spaces.
-/

namespace RicciFlow.CollapseModels

/-- No other lift of a point in the centered period strip is closer horizontally. -/
theorem strip_minimum (x s : ℝ) (hs : 0 ≤ s) (hx : |x| ≤ s / 2) (j : ℤ) :
    |x| ≤ |x + j * s| := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have h : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right h hs, neg_le_abs (x + j * s)]
  · simp [hj]
  · have h : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h hs, le_abs_self (x + j * s)]

/-- A circuit of the two horizontal flows over a rectangle changes height by its area. -/
theorem rectangle_height (x y z a b : ℝ) :
    let X := fun (d : ℝ) (p : ℝ × ℝ × ℝ) ↦ (p.1 + d, p.2.1, p.2.2)
    let Y := fun (d : ℝ) (p : ℝ × ℝ × ℝ) ↦ (p.1, p.2.1 + d, p.2.2 + p.1 * d)
    Y (-b) (X (-a) (Y b (X a (x, y, z)))) = (x, y, z + a * b) := by
  dsimp only
  ext <;> ring

/-- Two distinct short lifts of the same endpoint on a circle. -/
theorem overlapping_visits (u s r : ℝ) (hr : s ≤ r)
    (hu : 0 < u) (hv : u < s) :
    u ≠ u - s ∧ |u| < r ∧ |u - s| < r ∧ u - (u - s) = s := by
  rw [abs_of_pos hu, abs_of_neg (sub_neg.mpr hv)]
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

/-- Exact separation formula for radial projection from an annulus. -/
theorem radial_separation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (r s : ℝ) :
    ‖r • u - s • v‖ ^ 2 = (r - s) ^ 2 + r * s * ‖u - v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_one, sq_abs]
  ring

/-- The two coefficient derivatives cancel the latitude connection at every longitude. -/
theorem latitude_parallel (c b t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (b - c * s)) (c * Real.sin (b - c * t)) t ∧
    HasDerivAt (fun s ↦ Real.sin (b - c * s)) (-c * Real.cos (b - c * t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ b - c * s) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_sub b
  constructor
  · convert h.cos using 1
    ring
  · convert h.sin using 1
    ring

/-- The mean of the squared errors to opposite angular samples has a unique minimizer. -/
theorem paired_energy (x a y t : ℝ) :
    ((t - (x + a * Real.cos y)) ^ 2 + (t - (x + a * Real.cos (y + Real.pi))) ^ 2) / 2 =
      (a * Real.cos y) ^ 2 + (t - x) ^ 2 := by
  rw [Real.cos_add_pi]
  ring

/-- Independent planar rotations preserve the sum of squared coordinates. -/
theorem rotation_pair (s t : ℝ) (x y z w : ℝ) :
    let R := fun a b c : ℝ ↦ (b * Real.cos a - c * Real.sin a) ^ 2 +
      (b * Real.sin a + c * Real.cos a) ^ 2
    R s x y + R t z w = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  dsimp only
  linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq s +
    (z ^ 2 + w ^ 2) * Real.sin_sq_add_cos_sq t

end RicciFlow.CollapseModels
