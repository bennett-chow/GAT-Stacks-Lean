/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Estimates for the metric on orthonormal frames

These are pointwise or scalar steps. The geometric identifications of the connection,
curvature operator, and upper supporting functions are supplied in the chapter.
-/

namespace RicciFlow.FrameBounds

/-- Compare velocities written in two coframes with a common bound on the change. -/
theorem coframe_change {E : Type*} [NormedAddCommGroup E] (a b : E) (c r : ℝ)
    (hc : 0 ≤ c) (h : ‖a - b‖ ≤ c * r) (ha : r ≤ ‖a‖) (hb : r ≤ ‖b‖) :
    ‖a‖ ≤ (1 + c) * ‖b‖ ∧ ‖b‖ ≤ (1 + c) * ‖a‖ := by
  have ab := norm_sub_norm_le a b
  have ba := norm_sub_norm_le b a
  rw [norm_sub_rev] at ba
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb hc]
  · linarith [mul_le_mul_of_nonneg_left ha hc]

/-- Expand the quadratic form from the two columns of the curvature operator. -/
theorem tilted_plane (K b d s : ℝ) :
    ((K - 3 * b ^ 2 + s * d) + s * (d + s * b ^ 2)) / (1 + s ^ 2) =
      (K + (s ^ 2 - 3) * b ^ 2 + 2 * s * d) / (1 + s ^ 2) := by
  ring

/-- Control all slopes at the chosen point. -/
theorem slope_bounds (a s : ℝ) (ha : 0 ≤ a) :
    -a ≤ 2 * s * a / (1 + s ^ 2) ∧ 2 * s * a / (1 + s ^ 2) ≤ a := by
  have hp : 0 < 1 + s ^ 2 := by linarith [sq_nonneg s]
  constructor
  · apply (le_div_iff₀ hp).2
    linarith [mul_nonneg ha (sq_nonneg (s + 1))]
  · apply (div_le_iff₀ hp).2
    linarith [mul_nonneg ha (sq_nonneg (s - 1))]

/-- Every fixed vertical scale gives a violation at some positive integer frequency. -/
theorem frequency_witness (L C : ℝ) (hL : 0 < L) :
    ∃ k : ℕ, 0 < k ∧ 2 * (-1 : ℝ) * (L * k / 8) / (1 + (-1 : ℝ) ^ 2) < -C := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * C / L)
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have h := (div_lt_iff₀ hL).1 hk
  push_cast
  linarith

/-- A strict upper support violates minimality on one of two nearby arguments. -/
theorem support_minimum (f₀ f₁ f₂ u₀ u₁ u₂ : ℝ)
    (h₀ : f₀ = u₀) (h₁ : f₁ ≤ u₁) (h₂ : f₂ ≤ u₂) (h : u₁ + u₂ < 2 * u₀) :
    f₁ < f₀ ∨ f₂ < f₀ := by
  by_contra! hn
  linarith

end RicciFlow.FrameBounds
