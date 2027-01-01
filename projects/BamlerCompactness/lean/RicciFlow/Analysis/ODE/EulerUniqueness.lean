/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Uniqueness for the scalar radial Euler equation

A continuous solution of `t f'(t) = -j f(t)` on the unit radial interval
vanishes for positive integer j. At j = 0, its value at the origin determines it.
Only derivatives on the open interval are needed; no derivative at the origin
is assumed. The proof applies the fundamental theorem of calculus to `t^j f(t)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
namespace RadialTransport
/-- Continuity at the radial origin excludes every nonzero singular Euler mode. -/
theorem eq_zero_of_euler_equation (j : ℕ) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(j : ℝ) / t * f t) t)
    (hzero : j = 0 → f 0 = 0) : f 1 = 0 := by
  let F : ℝ → ℝ := fun t => t ^ j * f t
  have hF : ContinuousOn F (Icc 0 1) := continuousOn_id.pow j |>.mul hc
  have hFd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F 0 t := by
    have h := ((hasDerivAt_id t).pow j).mul (hd t ht)
    apply h.congr_deriv
    cases j with
    | zero => simp
    | succ k =>
      simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        id_eq, mul_one, pow_succ]
      field_simp [ne_of_gt ht.1]
      ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := (0 : ℝ)) (b := 1) zero_le_one hF hFd (intervalIntegrable_const (c := (0 : ℝ)))
  have hF0 : F 0 = 0 := by
    cases j with
    | zero => simp [F, hzero rfl]
    | succ k => simp [F]
  simpa [F, hF0] using hFTC.symm
end RadialTransport
