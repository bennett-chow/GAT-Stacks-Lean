/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scalar algebra for two - set concentration -/

set_option autoImplicit false
namespace ProbabilityTheory
/-- The square - root conditional - mean estimates yield the sharp two - set exponent. -/
theorem mul_le_exp_neg_sq_of_sqrt_log_bound
    {a b τ d : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (h : d ≤ 2 * Real.sqrt (τ * Real.log (1 / a)) +
      2 * Real.sqrt (τ * Real.log (1 / b))) :
    a * b ≤ Real.exp (-d^2 / (8 * τ)) := by
  have hla : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using ha1))
  have hlb : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa using hb1))
  have hsa := Real.sq_sqrt (mul_nonneg hτ.le hla)
  have hsb := Real.sq_sqrt (mul_nonneg hτ.le hlb)
  have hq := (sq_le_sq₀ hd (by positivity)).mpr h
  have hdq : d^2 ≤ 8 * τ * (Real.log (1/a)+Real.log (1/b)) := by
    nlinarith [sq_nonneg (Real.sqrt (τ * Real.log (1/a)) - Real.sqrt (τ * Real.log (1/b)))]
  calc
    a * b = Real.exp (Real.log (a * b)) := (Real.exp_log (mul_pos ha hb)).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (by positivity : 0 < 8 * τ)).mpr
      rw [Real.log_mul ha.ne' hb.ne']
      simp only [one_div, Real.log_inv] at hdq
      nlinarith
end ProbabilityTheory
