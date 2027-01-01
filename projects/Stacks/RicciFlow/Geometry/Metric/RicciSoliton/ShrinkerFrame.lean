/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Calculations on a potential level of a four-dimensional shrinker

These are real identities for entries and first derivatives. The geometric
hypotheses, tensor product rules and integral estimates are supplied in the text.
-/

namespace RicciFlow.Geometry.ShrinkerFrame

/-- Rotate an orthonormal pair in the plane of the largest sectional curvature.
The squared length of the two entries is one quarter of the squared eigenvalue gap. -/
-- BEGIN READER rotated_entries
theorem rotated_entries (x y a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (x * (a ^ 2 - b ^ 2) + 2 * y * a * b) ^ 2 +
    (y * (a ^ 2 - b ^ 2) - 2 * x * a * b) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    _ = (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ = _ := by rw [h]; ring
-- END READER rotated_entries

/-- Collect the three contractions in a smooth frame, without dividing by a gap.
The suffixes on the scalar entries denote directional derivatives. -/
-- BEGIN READER divergence_rows
theorem divergence_rows (b w x y b₁ b₂ w₃ x₁ x₂ y₁ y₂ t₁ t₂ q₁ q₂
    B₁₁ B₁₂ B₂₁ B₂₂ : ℝ) :
    ((b₁ / 2 + x₁ - 2 * y * t₁) + (y₂ + 2 * x * t₂) +
      ((w - (b / 2 + x)) * q₁ - y * q₂) =
      b₁ / 2 + (w - b / 2) * q₁ +
        (x₁ + y₂ - 2 * y * t₁ + 2 * x * t₂ - x * q₁ - y * q₂)) ∧
    ((y₁ + 2 * x * t₁) + (b₂ / 2 - x₂ + 2 * y * t₂) +
      ((w - (b / 2 - x)) * q₂ - y * q₁) =
      b₂ / 2 + (w - b / 2) * q₂ +
        (y₁ - x₂ + 2 * x * t₁ + 2 * y * t₂ - y * q₁ + x * q₂)) ∧
    ((w - (b / 2 + x)) * B₁₁ - y * B₁₂ +
      ((w - (b / 2 - x)) * B₂₂ - y * B₂₁) + w₃ =
      w₃ + (w - b / 2) * (B₁₁ + B₂₂) -
        x * (B₁₁ - B₂₂) - y * (B₁₂ + B₂₁)) := by
  constructor
  · ring
  constructor <;> ring
-- END READER divergence_rows

/-- Use a single divergence row with its signed error e. -/
-- BEGIN READER cancel_direction
theorem cancel_direction (γ w b dw db q Z e : ℝ)
    (h : db / 2 + (w - b / 2) * q + Z = e) :
    2 * γ * dw * db + (2 - γ + 4 * γ * w) * dw * q =
      (2 - γ) * dw * q + 2 * γ * b * dw * q - 4 * γ * dw * Z +
      4 * γ * dw * e := by
  rw [← h]
  ring
-- END READER cancel_direction

/-- Vanishing of the raw coefficient for every value of the trial curvature. -/
-- BEGIN READER coefficient_two
theorem coefficient_two (γ : ℝ) :
    (∀ w : ℝ, 0 < w → (2 - γ + 4 * γ * w) - 4 * γ * w = 0) ↔ γ = 2 := by
  constructor
  · intro h
    linarith [h 1 one_pos]
  · rintro rfl w _
    ring
-- END READER coefficient_two

/-- Move the trace-free derivative into the divergence of the contracted field.
The h and B terms denote the contractions with the level Hessian and the turning matrix. -/
-- BEGIN READER tracefree_transfer
theorem tracefree_transfer (w₁ w₂ w₃ Z₁ Z₂ Z₃ h B divJ : ℝ)
    (h₃ : Z₃ = -B) (hp : divJ = w₁ * Z₁ + w₂ * Z₂ + w₃ * Z₃ + h) :
    -8 * (w₁ * Z₁ + w₂ * Z₂) = -8 * divJ + 8 * (h - w₃ * B) := by
  rw [hp, h₃]
  ring
-- END READER tracefree_transfer

/-- A squared error bound suffices to recover the unweighted limit.
The variables are the masses divided by the Gaussian scale. -/
-- BEGIN READER squared_error
theorem squared_error (d v p C ε : ℝ) (hε : 0 < ε) (hp : 0 ≤ p)
    (hv : v ≤ C) (hcs : d ^ 2 ≤ v * p) (hs : C * p < ε ^ 2) :
    -ε < d ∧ d < ε := by
  have hd := lt_of_le_of_lt (hcs.trans (mul_le_mul_of_nonneg_right hv hp)) hs
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith
-- END READER squared_error

end RicciFlow.Geometry.ShrinkerFrame
