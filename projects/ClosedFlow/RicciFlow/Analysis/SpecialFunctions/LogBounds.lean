/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A square-root bound for logarithmic entropy

Continuity bounds `w * log w` on a compact interval. Substitute `w = sqrt z`
to obtain a uniform bound for `|z * log z| / sqrt z` without division at zero.
This is used for both compact parametrix entropy errors and noncompact Gaussian
tails. No probability normalization or positive lower density bound is assumed.
-/

open Set
namespace RicciFlow.Analysis

/-- On every bounded nonnegative interval, the absolute logarithmic entropy density
is bounded by a constant times the square root. The bound includes zero. -/
theorem exists_abs_mul_log_le_sqrt (A : ℝ) :
    ∃ C ≥ 0, ∀ z ∈ Icc (0 : ℝ) A, |z * Real.log z| ≤ C * Real.sqrt z := by
  obtain ⟨a, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) (Real.sqrt A)).Nonempty from ⟨0, le_rfl, Real.sqrt_nonneg A⟩)
    Real.continuous_mul_log.abs.continuousOn
  refine ⟨2 * |a * Real.log a|, by positivity, ?_⟩
  intro z hz
  have hbound := hmax (show Real.sqrt z ∈ Icc (0 : ℝ) (Real.sqrt A) from
    ⟨Real.sqrt_nonneg z, Real.sqrt_le_sqrt hz.2⟩)
  have hid : z * Real.log z =
      2 * Real.sqrt z * (Real.sqrt z * Real.log (Real.sqrt z)) := by
    rw [Real.log_sqrt hz.1]
    rw [show 2 * Real.sqrt z * (Real.sqrt z * (Real.log z / 2)) =
      (Real.sqrt z) ^ 2 * Real.log z by ring, Real.sq_sqrt hz.1]
  calc
    |z * Real.log z| = 2 * Real.sqrt z * |Real.sqrt z * Real.log (Real.sqrt z)| := by
      rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt z)]
    _ ≤ 2 * Real.sqrt z * |a * Real.log a| :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 * |a * Real.log a|) * Real.sqrt z := by ring

end RicciFlow.Analysis
