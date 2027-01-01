/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.SpecialFunctions.LogBounds
import Mathlib.Tactic.Linarith

/-! # Square-root decay for the squared logarithmic entropy -/
set_option autoImplicit false
open Set
namespace RicciFlow.Analysis

/-- On a bounded nonnegative density interval, the squared logarithmic density
is bounded by a constant times the square root, including zero density. -/
theorem exists_mul_log_sq_le_sqrt (A : ℝ) :
    ∃ C ≥ 0, ∀ z ∈ Icc (0 : ℝ) A, z * (Real.log z) ^ 2 ≤ C * Real.sqrt z := by
  obtain ⟨C, hC, hb⟩ := exists_abs_mul_log_le_sqrt (Real.sqrt A)
  refine ⟨4 * C ^ 2, by positivity, ?_⟩
  intro z hz
  have hh := hb (Real.sqrt z) ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hz.2⟩
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mpr hh
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hz.1,
    Real.sq_sqrt (Real.sqrt_nonneg z), Real.log_sqrt hz.1] at hs
  nlinarith only [hs]

end RicciFlow.Analysis
