/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialEnergyParameters
import RicciFlow.Bamler.Structure.AlmostRadialGradientSecondParameters

/-! # Common threshold for the full-dimensional radial potential

The last step after `eq_int_chi_X_small` in Bamler III combines the second
gradient moment and the third radial energy defect at half the target accuracy.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- Common half-accuracy threshold for gradient energy and radial energy defect. -/
def almostRadialFullDimensionThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (almostRadialEnergyThreshold n Y (ε / 2))
    (almostRadialGradientSecondThreshold n (ε / 2))

/-- The common threshold is positive and retains both half-accuracy caps. -/
theorem almostRadialFullDimensionThreshold_spec (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialFullDimensionThreshold n Y ε ∧
      almostRadialFullDimensionThreshold n Y ε ≤ almostRadialEnergyThreshold n Y (ε / 2) ∧
      almostRadialFullDimensionThreshold n Y ε ≤ almostRadialGradientSecondThreshold n (ε / 2) := by
  exact ⟨lt_min (almostRadialEnergyThreshold_spec n Y (half_pos hε)).1
    (almostRadialGradientSecondThreshold_spec n (half_pos hε)).1,
      min_le_left _ _, min_le_right _ _⟩

end RicciFlow.Bamler.Structure
