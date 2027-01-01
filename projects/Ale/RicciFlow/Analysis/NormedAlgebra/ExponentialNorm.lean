/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall

/-! # Exponential deviation in a real Banach algebra

The estimate follows from the actual exponential ODE and Grönwall. It does
not require the algebra to be commutative or the norm of one to equal one.
-/

noncomputable section
open Set
namespace NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
private local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _

/-- The exponential deviation is bounded by its scalar exponential majorant,
including in the zero algebra and without an assumption on the norm of one. -/
theorem norm_exp_sub_one_le_exp_norm_sub_one (x : A) :
    ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  let f : ℝ → A := fun t => exp (t • x) - 1
  have hd (t : ℝ) : HasDerivAt f (f t * x + x) t := by
    convert (hasDerivAt_exp_smul_const x t).sub_const 1 using 1
    simp only [f, sub_mul, one_mul, sub_add_cancel]
  have hb (t : ℝ) (_ : t ∈ Ico (0 : ℝ) 1) :
      ‖f t * x + x‖ ≤ ‖x‖ * ‖f t‖ + ‖x‖ := by
    calc
      _ ≤ ‖f t * x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ ‖f t‖ * ‖x‖ + ‖x‖ := by gcongr; exact norm_mul_le _ _
      _ = _ := by ring
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => (hd t).continuousAt.continuousWithinAt)
    (fun t (_ : t ∈ Ico (0 : ℝ) 1) => (hd t).hasDerivWithinAt)
    (show ‖f 0‖ ≤ 0 by simp [f]) hb (1 : ℝ) (by constructor <;> norm_num)
  have hg : gronwallBound 0 ‖x‖ ‖x‖ 1 = Real.exp ‖x‖ - 1 := by
    by_cases hx : ‖x‖ = 0
    · simp only [hx, gronwallBound_K0, zero_mul, zero_add, Real.exp_zero, sub_self]
    · simp only [gronwallBound_of_K_ne_0 hx, zero_mul, zero_add, div_self hx,
        one_mul, mul_one]
  simpa only [f, one_smul, sub_zero, hg] using hh

end NormedSpace
