/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Distances on the link and in its cone

Unwrap the horizontal cone of angle 2πb in the product with a line.
We compare the straight lifts and the path through its vertex. Convert
the chord to spherical distance and integrate the circumference.
-/

open Real

noncomputable section

namespace RicciFlow.Geometry.ConeChord

def chord (r δ : ℝ) : ℝ := 2 * r * sin (δ / 2)

variable {b θ φ r δ : ℝ}

-- BEGIN READER least_lift
theorem least_lift (hb : 0 ≤ b) (hθ : θ ≤ π) (n : ℤ) :
    b * θ ≤ |b * (θ + 2 * π * n)| := by
  rw [abs_mul, abs_of_nonneg hb]
  apply mul_le_mul_of_nonneg_left _ hb
  rcases le_or_gt 0 n with h | h
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (le_abs_self _)
  have hn : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
  apply le_trans _ (neg_le_abs _)
  nlinarith [mul_le_mul_of_nonneg_left hn pi_pos.le]
-- END READER least_lift

-- BEGIN READER euclidean
theorem euclidean (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hu : δ ≤ π) :
    √((r * cos δ - r) ^ 2 + (r * sin δ) ^ 2) = chord r δ := by
  have he : (r * cos δ - r) ^ 2 + (r * sin δ) ^ 2 = 2 * r ^ 2 * (1 - cos δ) := by
    linear_combination r ^ 2 * sin_sq_add_cos_sq δ
  have he' : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
    have hh := cos_two_mul (δ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hh
    linarith [sin_sq_add_cos_sq (δ / 2)]
  rw [he, he']
  have hs := sin_nonneg_of_nonneg_of_le_pi (x := δ / 2) (by linarith) (by linarith)
  rw [show 2 * r ^ 2 * (1 - (1 - 2 * sin (δ / 2) ^ 2)) = chord r δ ^ 2 by
    unfold chord; ring, sqrt_sq]
  unfold chord
  positivity
-- END READER euclidean

-- BEGIN READER shortest
theorem shortest (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ θ) (hθ : θ ≤ π)
    (n : ℤ) (h : |b * (θ + 2 * π * n)| ≤ π) :
    chord r (b * θ) ≤ chord r |b * (θ + 2 * π * n)| := by
  have h0 := mul_nonneg hb ht
  have h1 := least_lift hb hθ n
  unfold chord
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply strictMonoOn_sin.monotoneOn
  · constructor <;> linarith [pi_pos]
  · constructor <;> linarith [pi_pos]
  linarith
-- END READER shortest

-- BEGIN READER through_tip
theorem through_tip (hr : 0 ≤ r) (δ : ℝ) : chord r δ ≤ 2 * r := by
  exact mul_le_of_le_one_right (by positivity) (sin_le_one _)
-- END READER through_tip

-- BEGIN READER cone_law
theorem cone_law {d D : ℝ} (hd : 0 ≤ d) (hd' : d ≤ π) (hD : 0 ≤ D)
    (he : D ^ 2 = 2 - 2 * cos d) : d = 2 * arcsin (D / 2) := by
  have hc := cos_two_mul (d / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  have hs := sin_nonneg_of_nonneg_of_le_pi (x := d / 2) (by linarith) (by linarith)
  have heq : D / 2 = sin (d / 2) := by
    apply (sq_eq_sq₀ (by positivity) hs).mp
    linarith [sin_sq_add_cos_sq (d / 2)]
  rw [heq, arcsin_sin (by linarith [pi_pos]) (by linarith)]
  ring
-- END READER cone_law

-- BEGIN READER unwrapped
theorem unwrapped (hφ : 0 ≤ φ) (hp : φ ≤ π) (hδ : 0 ≤ δ) (hu : δ ≤ π) :
    arccos (cos φ ^ 2 + sin φ ^ 2 * cos δ) =
      2 * arcsin (chord (sin φ) δ / 2) := by
  let x := cos φ ^ 2 + sin φ ^ 2 * cos δ
  have ha : -1 ≤ x := by
    unfold x
    nlinarith [sin_sq_add_cos_sq φ, mul_le_mul_of_nonneg_left (neg_one_le_cos δ)
      (sq_nonneg (sin φ)), sq_nonneg (cos φ)]
  have hb : x ≤ 1 := by
    unfold x
    nlinarith [sin_sq_add_cos_sq φ, mul_le_mul_of_nonneg_left (cos_le_one δ)
      (sq_nonneg (sin φ))]
  have hs := sin_nonneg_of_nonneg_of_le_pi hφ hp
  have ht := sin_nonneg_of_nonneg_of_le_pi (x := δ / 2) (by linarith) (by linarith)
  apply cone_law (arccos_nonneg _) (arccos_le_pi _) (by unfold chord; positivity)
  rw [cos_arccos ha hb]
  have he' : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
    have hh := cos_two_mul (δ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hh
    linarith [sin_sq_add_cos_sq (δ / 2)]
  unfold x chord
  rw [he']
  linear_combination 2 * sin_sq_add_cos_sq φ
-- END READER unwrapped

-- BEGIN READER shortcut
theorem shortcut {D : ℝ} (hp : 0 < D) (hu : D ≤ 2) :
    D < 2 * arcsin (D / 2) := by
  have h := sin_lt (arcsin_pos.mpr (half_pos hp))
  rw [sin_arcsin (by linarith) (by linarith)] at h
  linarith
-- END READER shortcut

-- BEGIN READER meridian
theorem meridian (hb : 0 ≤ b) (hb' : b ≤ 1) (φ : ℝ) :
    (b * cos φ) ^ 2 + (-√(1 - (b * cos φ) ^ 2)) ^ 2 = 1 := by
  have ha : |b * cos φ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hb]
    exact (mul_le_of_le_one_right hb (abs_cos_le_one _)).trans hb'
  have hn : 0 ≤ 1 - (b * cos φ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (b * cos φ)]
  rw [neg_sq, sq_sqrt hn]
  ring
-- END READER meridian

-- BEGIN READER area
theorem area (b : ℝ) :
    (∫ φ in (0 : ℝ)..π, (2 * π * b) * sin φ) = 4 * π * b := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring
-- END READER area

-- BEGIN READER equal_area
theorem equal_area (hb : 0 < b) (hb' : b < 1) :
    4 * π * (√b) ^ 2 = 4 * π * b ∧ π * √b < π := by
  rw [sq_sqrt hb.le]
  exact ⟨rfl, mul_lt_of_lt_one_right pi_pos (by nlinarith [sq_sqrt hb.le])⟩
-- END READER equal_area

end RicciFlow.Geometry.ConeChord

end
