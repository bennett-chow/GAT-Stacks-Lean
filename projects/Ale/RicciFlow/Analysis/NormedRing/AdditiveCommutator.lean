/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Quadratic additive commutator bound near the identity -/

/-- The additive commutator depends quadratically on the deviations from one. -/
theorem norm_mul_sub_mul_le_two_mul_norm_sub_one {R : Type*} [SeminormedRing R]
    (a b : R) : ‖a * b - b * a‖ ≤ 2 * ‖a - 1‖ * ‖b - 1‖ := by
  calc
    _ = ‖(a - 1) * (b - 1) - (b - 1) * (a - 1)‖ := by
      simp_rw [sub_one_mul, mul_sub_one]
      abel_nf
    _ ≤ ‖(a - 1) * (b - 1)‖ + ‖(b - 1) * (a - 1)‖ := norm_sub_le ..
    _ ≤ ‖a - 1‖ * ‖b - 1‖ + ‖b - 1‖ * ‖a - 1‖ :=
      add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ = _ := by ring
