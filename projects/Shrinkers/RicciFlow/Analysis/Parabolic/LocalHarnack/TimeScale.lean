/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-! # A single geometric time horizon for local heat and Sobolev estimates -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- Short-time horizon adapted to Ricci curvature and the reference radius. -/
def localSobolevHeatTime (κ r : ℝ) : ℝ := r ^ 2 / (8 * (1 + κ * r ^ 2))

/-- The chosen horizon is strictly positive at every positive radius. -/
theorem localSobolevHeatTime_pos {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) :
    0 < localSobolevHeatTime κ r := by
  unfold localSobolevHeatTime
  positivity

/-- Every time below the horizon meets the local Harnack time condition and
has parabolic radius at most half the reference radius. -/
theorem localSobolevHeatTime_controls {κ r t : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (ht : 0 < t) (htT : t ≤ localSobolevHeatTime κ r) :
    (2 * t) * (κ + ((r / 2)⁻¹) ^ 2) ≤ 1 ∧ Real.sqrt t ≤ r / 2 := by
  have hden : 0 < 8 * (1 + κ * r ^ 2) := by positivity
  have hmul : t * (8 * (1 + κ * r ^ 2)) ≤ r ^ 2 :=
    (le_div_iff₀ hden).mp htT
  have hcurv : 0 ≤ κ * r ^ 2 := mul_nonneg hκ (sq_nonneg r)
  have htbound : t ≤ r ^ 2 / 8 := by nlinarith [mul_nonneg ht.le hcurv]
  constructor
  · have hi : ((r / 2)⁻¹) ^ 2 = 4 / r ^ 2 := by field_simp; ring
    rw [hi]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    have heq : (2 * t) * (κ + 4 / r ^ 2) * r ^ 2 =
        2 * t * (κ * r ^ 2 + 4) := by field_simp
    rw [heq]
    nlinarith [mul_nonneg ht.le hcurv]
  · apply (Real.sqrt_le_left (by positivity : 0 ≤ r / 2)).mpr
    nlinarith [sq_nonneg r]

end RicciFlow.Analysis.Parabolic
