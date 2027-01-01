/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The radial Jacobi calculation for Hamilton's cigar -/

noncomputable section

namespace RicciFlow.CigarRadialCurvature

/-- Differentiate the circumference radius of the cigar in arclength. -/
theorem radius_derivative (s : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
  have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  convert h using 1
  · ext x
    exact Real.tanh_eq_sinh_div_cosh x
  · congr 1
    nlinarith only [Real.cosh_sq_sub_sinh_sq s]

/-- The Jacobi equation for the cigar's circumference radius, including the tip. -/
theorem radius_jacobi_equation (s : ℝ) :
    deriv (deriv Real.tanh) s + (2 / Real.cosh s ^ 2) * Real.tanh s = 0 := by
  have h1 : deriv Real.tanh = fun u => 1 / Real.cosh u ^ 2 :=
    funext fun u => (radius_derivative u).deriv
  rw [h1]
  change deriv ((fun _ : ℝ => (1 : ℝ)) / Real.cosh ^ 2) s + _ = _
  rw [((hasDerivAt_const s (1 : ℝ)).div ((Real.hasDerivAt_cosh s).pow 2)
    (pow_ne_zero 2 (Real.cosh_pos s).ne')).deriv, Real.tanh_eq_sinh_div_cosh]
  simp only [Pi.pow_apply]
  field_simp
  ring
-- End of radius_jacobi_equation

/-- At positive radius the radial Jacobi quotient determines the Gaussian curvature. -/
theorem radial_quotient (s : ℝ) (hs : 0 < s) :
    -deriv (deriv Real.tanh) s / Real.tanh s = 2 / Real.cosh s ^ 2 := by
  apply (div_eq_iff ?_).2
  · linarith [radius_jacobi_equation s]
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_pos_iff.mpr hs).ne' (Real.cosh_pos s).ne'
-- End of radial_quotient

end RicciFlow.CigarRadialCurvature
