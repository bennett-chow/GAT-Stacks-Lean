/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A scalar cutoff with specified inner and outer thresholds

The explicit cutoff equals one below the first threshold and zero above the
second. It is intended in particular for squared normal-distance phases.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped ContDiff

namespace Real

/-- The descending smooth transition from one to zero between `a` and `b`. -/
def smoothCutoff (a b x : ℝ) : ℝ := 1 - smoothTransition ((x - a) / (b - a))

/-- The explicit cutoff is smooth, including at both thresholds. -/
theorem contDiff_smoothCutoff (a b : ℝ) : ContDiff ℝ ∞ (smoothCutoff a b) := by
  exact contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a)))

/-- The cutoff equals one on the inner closed half-line. -/
theorem smoothCutoff_eq_one {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    smoothCutoff a b x = 1 := by
  rw [smoothCutoff, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le), sub_zero]

/-- The cutoff vanishes on the outer closed half-line. -/
theorem smoothCutoff_eq_zero {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    smoothCutoff a b x = 0 := by
  rw [smoothCutoff, smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)), sub_self]

/-- The cutoff has values in the closed unit interval. -/
theorem smoothCutoff_mem_Icc (a b x : ℝ) : smoothCutoff a b x ∈ Set.Icc 0 1 := by
  constructor
  · exact sub_nonneg.mpr (smoothTransition.le_one _)
  · exact sub_le_self _ (smoothTransition.nonneg _)

end Real
