/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! # Real realization of rational quadratic algebras -/

namespace QuadraticAlgebra

/-- The real realization taking the distinguished square root to the nonnegative root. -/
noncomputable def realSqrtHom (d : ℚ) (hd : 0 ≤ d) : QuadraticAlgebra ℚ d 0 →+* ℝ :=
  (lift (R := ℚ) (a := d) (b := 0) (A := ℝ) ⟨Real.sqrt (d : ℝ), by
    simpa using Real.mul_self_sqrt (show (0 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd)⟩).toRingHom

/-- The realization has the stated rational-pair coordinates. -/
theorem realSqrtHom_apply (d : ℚ) (hd : 0 ≤ d) (z : QuadraticAlgebra ℚ d 0) :
    realSqrtHom d hd z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt (d : ℝ) := by
  simp [realSqrtHom, lift, Algebra.smul_def]

/-- Nonsquare rational radicands give faithful real realizations. -/
theorem realSqrtHom_injective (d : ℚ) (hd : 0 ≤ d) [Fact (¬ IsSquare d)] :
    Function.Injective (realSqrtHom d hd) := (realSqrtHom d hd).injective

end QuadraticAlgebra
