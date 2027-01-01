/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The two-ball volume ratio under actual doubling -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- Two doubling inequalities reduce the Gaussian volume ratio to the inverse
square root of the two original positive ball volumes. -/
theorem doubling_volume_ratio_le
    {vx vy ax ay D : ℝ} (hx : 0 < vx) (hy : 0 < vy)
    (hay : 0 ≤ ay) (hD : 0 ≤ D)
    (hX : ax ≤ D * vx) (hY : ay ≤ D * vy) :
    Real.sqrt (ax * ay) / (vx * vy) ≤ D / Real.sqrt (vx * vy) := by
  have hp : 0 < vx * vy := mul_pos hx hy
  have hr : 0 < Real.sqrt (vx * vy) := Real.sqrt_pos.mpr hp
  have hroot := Real.sqrt_le_sqrt
    (mul_le_mul hX hY hay (mul_nonneg hD hx.le))
  have he : (D * vx) * (D * vy) = D ^ 2 * (vx * vy) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD] at hroot
  have hh := div_le_div_of_nonneg_right hroot hp.le
  have hc : D * Real.sqrt (vx * vy) / (vx * vy) = D / Real.sqrt (vx * vy) := by
    apply (div_eq_div_iff hp.ne' hr.ne').mpr
    nlinarith [Real.sq_sqrt hp.le]
  exact hh.trans_eq hc

end RicciFlow.Analysis.Parabolic
