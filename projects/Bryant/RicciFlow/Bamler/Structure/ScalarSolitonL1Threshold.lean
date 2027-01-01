/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonL1

/-! # An explicit smallness threshold for the scalar soliton modulus -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- A positive threshold controlling both the analytic small-parameter range
and the scalar L1 error by a prescribed positive tolerance. -/
def scalarSolitonL1Threshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (1 / 4) (min (ε / 6)
    ((ε / (4 * (Real.sqrt (scalarDefectSquareTimeConstant n Y + 2 * Y ^ 2) + 1))) ^ 2))

theorem scalarSolitonL1Threshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < scalarSolitonL1Threshold n Y ε := by
  unfold scalarSolitonL1Threshold
  have hs := Real.sqrt_nonneg (scalarDefectSquareTimeConstant n Y + 2 * Y ^ 2)
  positivity

/-- Every parameter below the explicit threshold has L1
modulus at most the requested tolerance. -/
theorem scalarSolitonL1Error_le_of_le_threshold
    (n : ℕ) (Y : ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hsmall : δ ≤ scalarSolitonL1Threshold n Y ε) :
    scalarSolitonL1Error n Y δ ≤ ε := by
  let c := Real.sqrt (scalarDefectSquareTimeConstant n Y + 2 * Y ^ 2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 < 4 * (c + 1) := by positivity
  have hb := hsmall.trans (min_le_right (1 / 4 : ℝ) _)
  have hlinear : δ ≤ ε / 6 := hb.trans (min_le_left _ _)
  have hsq : δ ≤ (ε / (4 * (c + 1))) ^ 2 := hb.trans (min_le_right _ _)
  have hroot : Real.sqrt δ ≤ ε / (4 * (c + 1)) := by
    have hh := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (div_nonneg hε.le hd.le)] at hh
  have hproduct := (le_div_iff₀ hd).mp hroot
  change 3 * δ + 2 * Real.sqrt δ * c ≤ ε
  nlinarith only [hlinear, hproduct, Real.sqrt_nonneg δ]

end RicciFlow.Bamler.Structure
