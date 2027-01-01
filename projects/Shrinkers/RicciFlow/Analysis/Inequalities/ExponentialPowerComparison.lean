/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A power comparison gives an exponential lower bound -/

set_option autoImplicit false
namespace Real

/-- Reverse a positive power comparison while retaining its normalization.
The exponent may be any positive real number. -/
theorem exp_lower_of_density_power_comparison {d C l v f : ℝ}
    (hd : 0 < d) (hC : 0 < C) (hl : 0 < l) (hv : 0 < v)
    (hpow : d * exp (-f) ≤ C * v ^ l) :
    exp ((log d - log C) / l) * exp (-l⁻¹ * f) ≤ v := by
  have hh := log_le_log (mul_pos hd (exp_pos _)) hpow
  rw [log_mul hd.ne' (exp_pos _).ne', log_exp,
    log_mul hC.ne' (rpow_pos_of_pos hv _).ne', log_rpow hv] at hh
  have hdiv : (log d - log C - f) / l ≤ log v :=
    (div_le_iff₀ hl).mpr (by linarith only [hh])
  rw [← exp_add, ← exp_log hv]
  apply exp_le_exp.mpr
  convert hdiv using 1
  ring

end Real
