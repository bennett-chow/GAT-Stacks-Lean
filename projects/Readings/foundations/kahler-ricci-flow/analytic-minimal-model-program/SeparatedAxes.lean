/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Second derivatives of a separated potential

The derivatives are evaluated in a chart centered at the point under
consideration. Smoothness is needed to interpret these quantities as
the Hessian of a metric potential. The identities themselves use only
translation invariance of derivatives and the derivative of a constant.
-/

namespace Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate along b, then along a. -/
noncomputable def axisDerivative (f : E → ℝ) (a b : E) : ℝ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => f (s • a + t • b)) 0) 0

/-- The symmetric real Hessian on a pair of constant directions. -/
noncomputable def axisHessian (f : E → ℝ) (a b : E) : ℝ :=
  (axisDerivative f a b + axisDerivative f b a) / 2

/-- Symmetry does not depend on which derivative was taken first. -/
theorem axisHessian_comm (f : E → ℝ) (a b : E) :
    axisHessian f a b = axisHessian f b a := by
  rw [axisHessian, axisHessian, add_comm]

/-- On the diagonal one recovers the usual real line second derivative. -/
theorem axisHessian_self (f : E → ℝ) (a : E) :
    axisHessian f a a = deriv (deriv (fun t : ℝ => f (t • a))) 0 := by
  have he (s : ℝ) : deriv (fun t : ℝ => f (s • a + t • a)) 0 =
      deriv (fun t : ℝ => f (t • a)) s := by
    simp_rw [← add_smul]
    simpa using (deriv_comp_const_add (f := fun t : ℝ => f (t • a)) (a := s) (x := 0))
  simp only [axisHessian, axisDerivative, he]
  ring

/-- Restriction to the spatial factor removes the constant flat potential. -/
theorem axisHessian_left (f : E → ℝ) (g : F → ℝ) (a b : E) :
    axisHessian (fun x : E × F => f x.1 + g x.2) (a, 0) (b, 0) = axisHessian f a b := by
  simp [axisHessian, axisDerivative, deriv_add_const]

/-- Restriction to the flat factor removes the constant spatial potential. -/
theorem axisHessian_right (f : E → ℝ) (g : F → ℝ) (a b : F) :
    axisHessian (fun x : E × F => f x.1 + g x.2) (0, a) (0, b) = axisHessian g a b := by
  simp [axisHessian, axisDerivative, deriv_const_add]

/-- Differentiating first along one factor leaves a function independent
of the other factor, for either order. -/
theorem axisHessian_mixed (f : E → ℝ) (g : F → ℝ) (a : E) (b : F) :
    axisHessian (fun x : E × F => f x.1 + g x.2) (a, 0) (0, b) = 0 := by
  simp [axisHessian, axisDerivative, deriv_add_const, deriv_const_add]

end Real
