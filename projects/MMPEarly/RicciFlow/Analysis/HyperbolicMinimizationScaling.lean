/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.HyperbolicMinimization
import Mathlib.Tactic.Ring

/-!
# Positive common scaling of the hyperbolic minimizer

The objective is linear in its two coefficients. Positive common scaling cancels
in the actual minimizer formula, including zero moment and totalized values off
the strict coefficient cone. On that cone the existing unique-minimum theorem
gives its geometric minimizing meaning.
-/

noncomputable section
open scoped InnerProductSpace

namespace HyperbolicMinimization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The actual objective is homogeneous in both coefficients together. -/
theorem objective_mul_smul (a : ℝ) (b c : V) (q : ℝ) :
    objective (q * a) (q • b) c = q * objective a b c := by
  simp only [objective, real_inner_smul_left]
  ring

/-- Positive common scaling leaves the actual formula unchanged, also at zero moment. -/
theorem minimizer_mul_smul (a : ℝ) (b : V) (q : ℝ) (hq : 0 < q) :
    minimizer (q * a) (q • b) = minimizer a b := by
  unfold minimizer
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
  rw [show (q * a) ^ 2 - (q * ‖b‖) ^ 2 = q ^ 2 * (a ^ 2 - ‖b‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]

end HyperbolicMinimization
