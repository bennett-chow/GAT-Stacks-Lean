/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Following the class of a Kähler–Ricci flow

The vector space models closed forms and the submodule models exact forms.
The geometric decomposition and Stokes' theorem are inputs. For a product of
round spheres we also check the first time at the axes and a uniform distance
bound from the two path estimates in the text.
-/

namespace RicciFlow.Geometry.KahlerClassLine

/-- Project a potential decomposition to the quotient by exact forms. -/
-- BEGIN READER class_motion
theorem class_motion {E : Type*} [AddCommGroup E] [Module ℝ E]
    (exactForms : Submodule ℝ E) {ω ω₀ ρ η : E} {t : ℝ}
    (hω : ω = ω₀ - (2 * t) • ρ + η) (hη : η ∈ exactForms) :
    exactForms.mkQ ω = exactForms.mkQ ω₀ - (2 * t) • exactForms.mkQ ρ := by
  have hz : exactForms.mkQ η = 0 := (Submodule.Quotient.mk_eq_zero exactForms).mpr hη
  rw [hω, map_add, map_sub, map_smul, hz, add_zero]
-- END READER class_motion

/-- Integrating over a closed oriented surface is linear and kills exact forms. -/
-- BEGIN READER surface_area
theorem surface_area {E : Type*} [AddCommGroup E] [Module ℝ E]
    (exactForms : Submodule ℝ E) (period : E →ₗ[ℝ] ℝ)
    (stokes : ∀ ξ ∈ exactForms, period ξ = 0) {ω ω₀ ρ η : E} {t : ℝ}
    (hω : ω = ω₀ - (2 * t) • ρ + η) (hη : η ∈ exactForms) :
    period ω = period ω₀ - 2 * t * period ρ := by
  rw [hω, map_add, map_sub, map_smul, stokes η hη, add_zero, smul_eq_mul]
-- END READER surface_area

/-- On the projective line the Ricci integral is four pi. Positive area limits time. -/
-- BEGIN READER projective_time
theorem projective_time {area area₀ t : ℝ}
    (h : area = area₀ - 2 * t * (4 * Real.pi)) (hpos : 0 < area) :
    t < area₀ / (8 * Real.pi) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith
-- END READER projective_time

/-- The product coefficients are simultaneously positive exactly before this time. -/
-- BEGIN READER first_axis
theorem first_axis (a b t : ℝ) :
    0 < a - 2 * t ∧ 0 < b - 2 * t ↔ t < min a b / 2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_min_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
-- END READER first_axis

/-- At the first axis the squared radius left over is the difference of the two. -/
-- BEGIN READER remaining_radius
theorem remaining_radius {a b : ℝ} (hab : a ≤ b) :
    let T := min a b / 2
    (a - 2 * T, b - 2 * T) = (0, b - a) := by
  dsimp only
  rw [min_eq_left hab]
  congr 1 <;> ring
-- END READER remaining_radius

/-- Uniform error for projection onto the surviving factor from the two path bounds. -/
-- BEGIN READER projection_error
theorem projection_error {a b t d x y : ℝ} (hab : a ≤ b) (ht : 0 ≤ a - 2 * t)
    (hx : x ≤ Real.pi) (hy : 0 ≤ y) (hy' : y ≤ Real.pi)
    (lower : Real.sqrt (b - 2 * t) * y ≤ d)
    (upper : d ≤ Real.sqrt (a - 2 * t) * x + Real.sqrt (b - 2 * t) * y) :
    0 ≤ d - Real.sqrt (b - a) * y ∧
      d - Real.sqrt (b - a) * y ≤ 2 * Real.pi * Real.sqrt (a - 2 * t) := by
  have hs : Real.sqrt (b - 2 * t) ≤ Real.sqrt (b - a) + Real.sqrt (a - 2 * t) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt ht]
    linarith [mul_nonneg (Real.sqrt_nonneg (b - a)) (Real.sqrt_nonneg (a - 2 * t))]
  constructor
  · apply sub_nonneg.mpr
    exact le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hy) lower
  · have hx₁ := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (a - 2 * t))
    have hy₁ := mul_le_mul_of_nonneg_left hy' (Real.sqrt_nonneg (a - 2 * t))
    linarith [mul_le_mul_of_nonneg_right hs hy]
-- END READER projection_error

end RicciFlow.Geometry.KahlerClassLine
