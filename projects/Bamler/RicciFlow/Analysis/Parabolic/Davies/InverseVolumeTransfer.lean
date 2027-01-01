/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Moving an inverse Gaussian volume factor to the larger radius -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- Two-step doubling transfers the inverse square-root product of positive
small ball volumes to the larger ball volumes with exactly a squared factor. -/
theorem inverse_sqrt_volume_transfer
    {vx vy Vx Vy D : ℝ} (hx : 0 < vx) (hy : 0 < vy) (hX : 0 < Vx) (hY : 0 < Vy)
    (hDx : Vx ≤ D ^ 2 * vx) (hDy : Vy ≤ D ^ 2 * vy) :
    1 / Real.sqrt (vx * vy) ≤ D ^ 2 / Real.sqrt (Vx * Vy) := by
  have hs := Real.sqrt_le_sqrt
    (mul_le_mul hDx hDy hY.le (mul_nonneg (sq_nonneg D) hx.le))
  have he : (D ^ 2 * vx) * (D ^ 2 * vy) = (D ^ 2) ^ 2 * (vx * vy) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg D)] at hs
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hx hy))
    (Real.sqrt_pos.mpr (mul_pos hX hY))).mpr
  simpa only [one_mul] using hs

end RicciFlow.Analysis.Parabolic
