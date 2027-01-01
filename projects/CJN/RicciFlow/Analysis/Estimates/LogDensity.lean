/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Elementary logarithmic estimates for a positive density. -/

namespace RicciFlow.Analysis

/-- A one-sided logarithmic upper bound controls the absolute logarithm by
an inverse density plus that bound. Multiplication by the density is integrable. -/
theorem abs_log_le_inv_add_of_log_le {u L : ℝ} (hu : 0 < u) (hL : 0 ≤ L)
    (hlog : Real.log u ≤ L) : |Real.log u| ≤ u⁻¹ + L := by
  have hlo := Real.one_sub_inv_le_log_of_pos hu
  have hi : 0 < u⁻¹ := inv_pos.mpr hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A polynomial positive-time upper bound gives at most logarithmic growth
of the logarithm, without requiring the time to be at most one. -/
theorem log_le_of_polynomial_upper {u A p t : ℝ} (hu : 0 < u) (hA : 0 < A)
    (hp : 0 ≤ p) (ht : 0 < t) (hub : u ≤ A * t ^ (-p)) :
    Real.log u ≤ |Real.log A| + p * |Real.log t| := by
  have hlog := Real.log_le_log hu hub
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos ht (-p)).ne', Real.log_rpow ht] at hlog
  have ha := le_abs_self (Real.log A)
  have hb := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log t)) hp
  nlinarith

end RicciFlow.Analysis
