/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Uniform scale budget after physical-time-preserving normalization -/
namespace RicciFlow.VolumeDichotomy

/-- Two coordinate distortion factors of two leave one dimension-dependent
r⁻² budget, independent of the point, chart and smoothing tolerance. -/
theorem normalized_joint_radius_phase_budget
    (n : ℕ) {r : ℝ} (small : r ≤ 1) :
    2*(2*(4/(3*r)) + 2*((n : ℝ)^2+1)/(3*r^2)) ≤
      4*((n : ℝ)^2+5)/(3*r^2) := by
  calc
    _ = (16*r + 4*((n : ℝ)^2+1))/(3*r^2) := by
      field_simp
      ; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- The four-dimensional original rows require at most 28/r² in G₁. -/
theorem normalized_joint_radius_phase_budget_four
    {r : ℝ} (small : r ≤ 1) :
    2*(2*(4/(3*r)) + 2*((4 : ℝ)^2+1)/(3*r^2)) ≤ 28/r^2 := by
  convert normalized_joint_radius_phase_budget 4 small using 1 ; norm_num
  ring

/-- The same uniform scale budget meets the global smoothing engine's
normalization L≥1. -/
theorem one_le_normalized_joint_radius_phase_budget_four
    {r : ℝ} (positive : 0 < r) (small : r ≤ 1) : 1 ≤ 28/r^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  have square : r^2 ≤ 1 := by nlinarith
  nlinarith
end RicciFlow.VolumeDichotomy
