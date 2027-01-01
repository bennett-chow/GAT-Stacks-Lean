/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Meridian arclength and the two marked latitudes on Hamilton's cigar

The meridian is parametrized by distance from the tip. We compute the speed
of its radius and height and follow the point corresponding to a fixed planar
radius. In the picture all radii are nonnegative.
-/

namespace RicciFlow.Geometry.CigarMeridian

open Real

/-- Axial position for the isometric surface of revolution. -/
noncomputable def height (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, tanh u * √(1 + 1 / cosh u ^ 2)

/-- Transverse velocity in meridian arclength. -/
-- BEGIN READER radius_derivative
theorem radius_derivative (s : ℝ) :
    HasDerivAt Real.tanh (1 / cosh s ^ 2) s := by
  have hd := (hasDerivAt_sinh s).div (hasDerivAt_cosh s) (cosh_pos s).ne'
  simp only [← sq, cosh_sq_sub_sinh_sq] at hd
  rw [show Real.tanh = Real.sinh / Real.cosh by funext x; exact tanh_eq_sinh_div_cosh x]
  exact hd
-- END READER radius_derivative

/-- The fundamental theorem of calculus gives the axial velocity. -/
-- BEGIN READER height_derivative
theorem height_derivative (s : ℝ) :
    HasDerivAt height (tanh s * √(1 + 1 / cosh s ^ 2)) s := by
  have hc : Continuous (fun u : ℝ => tanh u * √(1 + 1 / cosh u ^ 2)) :=
    (continuous_iff_continuousAt.mpr fun u => (radius_derivative u).continuousAt).mul
      (continuous_const.add (continuous_const.div (continuous_cosh.pow 2)
        fun u => pow_ne_zero _ (cosh_pos u).ne')).sqrt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
-- END READER height_derivative

/-- The computed planar profile has speed one, including at the tip. -/
-- BEGIN READER meridian_speed
theorem meridian_speed (s : ℝ) :
    deriv Real.tanh s ^ 2 + deriv height s ^ 2 = 1 := by
  rw [(radius_derivative s).deriv, (height_derivative s).deriv, mul_pow,
    Real.sq_sqrt (by positivity), tanh_eq_sinh_div_cosh, div_pow (sinh s),
    show sinh s ^ 2 = cosh s ^ 2 - 1 by linarith [cosh_sq_sub_sinh_sq s]]
  have h := cosh_pos s
  field_simp
  ring
-- END READER meridian_speed

/-- A fixed planar radius moves toward the tip in the stationary model. -/
-- BEGIN READER ink_velocity
theorem ink_velocity (r t : ℝ) :
    HasDerivAt (fun u => arsinh (exp (-2 * u) * r))
      (-2 * tanh (arsinh (exp (-2 * t) * r))) t := by
  have hd := ((((hasDerivAt_id' t).const_mul (-2)).exp).mul_const r).arsinh
  apply hd.congr_deriv
  rw [tanh_arsinh]
  simp only [div_eq_mul_inv]
  ring
-- END READER ink_velocity

/-- A radius transported by the inverse dilation has fixed meridian distance. -/
-- BEGIN READER thread_stationary
theorem thread_stationary (r t : ℝ) :
    arsinh (exp (-2 * t) * (exp (2 * t) * r)) = arsinh r := by
  rw [← mul_assoc, ← Real.exp_add, show -2 * t + 2 * t = 0 by ring,
    Real.exp_zero, one_mul]
-- END READER thread_stationary

end RicciFlow.Geometry.CigarMeridian
