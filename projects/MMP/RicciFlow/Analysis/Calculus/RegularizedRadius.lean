/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The actual derivative of a smooth regularized radius -/
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Genuine derivative of a globally smooth regularized radius. -/
theorem hasFDerivAt_sqrt_norm_sq_add {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (fun z : E => Real.sqrt (‖z‖ ^ 2 + ε))
      ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ • innerSL ℝ x) x := by
  have hs : ‖x‖ ^ 2 + ε ≠ 0 := ne_of_gt (by positivity)
  convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε).sqrt hs using 1
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring
