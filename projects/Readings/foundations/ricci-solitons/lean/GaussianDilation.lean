/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Gaussian factor of a shrinking or expanding soliton

The gradient is the linear field x ↦ b • x. On the interval where 1 − 2bt is
positive we differentiate its time-dependent dilation in space and time.
The scalar q in the product pairing represents the other factor's metric.
-/

namespace RicciFlow.Geometry.GaussianDilation

/-- The quadratic soliton potential, with value zero at the origin. -/
noncomputable def potential {E : Type*} [NormedAddCommGroup E] (b : ℝ) (x : E) : ℝ :=
  (b / 2) * ‖x‖ ^ 2

/-- The spatial map on the flat factor. The scale must be positive in the flow. -/
noncomputable def dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b t : ℝ) (x : E) : E :=
  (Real.sqrt (1 - 2 * b * t))⁻¹ • x

/-- The differential of the potential pairs the radial field with the input. -/
-- BEGIN READER potential_derivative
theorem potential_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ) (x : E) :
    HasFDerivAt (potential b) (innerSL ℝ (b • x)) x := by
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (b / 2)
  change HasFDerivAt (potential b) _ x at hd
  convert hd using 1
  ext v
  simp [two_smul]
  ring
-- END READER potential_derivative

/-- The derivative of the radial field is b times the identity. -/
-- BEGIN READER radial_derivative
theorem radial_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (x : E) :
    HasFDerivAt (fun y : E => b • y) (b • ContinuousLinearMap.id ℝ E) x := by
  exact (hasFDerivAt_id (𝕜 := ℝ) x).const_smul b
-- END READER radial_derivative

/-- The dilation solves the soliton equation for the moving coordinates. -/
-- BEGIN READER flow_velocity
theorem flow_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b t : ℝ) (h : 0 < 1 - 2 * b * t) (x : E) :
    HasDerivAt (fun s => dilation b s x)
      ((b / (1 - 2 * b * t)) • dilation b t x) t := by
  have hc : HasDerivAt (fun s => 1 - 2 * b * s) (-(2 * b)) t := by
    simpa using! ((hasDerivAt_id' t).const_mul (2 * b)).const_sub 1
  have hs := Real.sqrt_pos.mpr h
  have hd := ((hc.sqrt h.ne').inv hs.ne').smul_const x
  apply hd.congr_deriv
  change (-(-(2 * b) / (2 * Real.sqrt (1 - 2 * b * t))) /
    Real.sqrt (1 - 2 * b * t) ^ 2) • x = _
  rw [Real.sq_sqrt h.le, dilation, smul_smul]
  congr 1
  field_simp
-- END READER flow_velocity

/-- Only the metric of the other factor picks up the overall scale. -/
-- BEGIN READER product_pairing
theorem product_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b t : ℝ) (h : 0 < 1 - 2 * b * t) (x v w : E) (q : ℝ) :
    (1 - 2 * b * t) * (q + inner ℝ (fderiv ℝ (dilation b t) x v)
      (fderiv ℝ (dilation b t) x w)) =
      (1 - 2 * b * t) * q + inner ℝ v w := by
  have hd := radial_derivative (Real.sqrt (1 - 2 * b * t))⁻¹ x
  have hmap (z : E) : fderiv ℝ (dilation b t) x z =
      (Real.sqrt (1 - 2 * b * t))⁻¹ • z := by
    unfold dilation
    rw [hd.fderiv]
    rfl
  rw [hmap, hmap, real_inner_smul_left, real_inner_smul_right, mul_add,
    ← mul_assoc _ _ (inner ℝ v w), ← sq, inv_pow, Real.sq_sqrt h.le,
    ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
-- END READER product_pairing

/-- Even for two distinct marked levels the axial separation is restored exactly. -/
-- BEGIN READER distance_restored
theorem distance_restored {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b t : ℝ) (h : 0 < 1 - 2 * b * t) (x y : E) :
    Real.sqrt (1 - 2 * b * t) * dist (dilation b t x) (dilation b t y) = dist x y := by
  have hroot := Real.sqrt_pos.mpr h
  rw [dilation, dilation, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hroot), ← mul_assoc, mul_inv_cancel₀ hroot.ne', one_mul,
    dist_eq_norm]
-- END READER distance_restored

end RicciFlow.Geometry.GaussianDilation
