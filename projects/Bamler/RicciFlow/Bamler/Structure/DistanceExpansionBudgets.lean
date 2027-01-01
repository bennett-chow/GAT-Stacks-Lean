/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ShortDistanceExpansion
import RicciFlow.Bamler.Structure.ShortDistanceExpansionThreshold

/-! # Short-step constants in the original distance-expansion parameters -/

set_option autoImplicit false
noncomputable section
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- Transport budget at the quarter-step comparison scale. -/
def distanceExpansionTransportBudget (D β : ℝ) : ℝ≥0 :=
  ⟨2 * |D| / Real.sqrt β, by positivity⟩

/-- Common terminal-gap budget at the quarter-step comparison scale. -/
def distanceExpansionTerminalBudget (β : ℝ) : ℝ≥0 := ⟨8 * β⁻¹ ^ 2, by positivity⟩

theorem sqrt_distanceExpansion_quarter_scale {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) :
    Real.sqrt ((β / 4) * r ^ 2) = Real.sqrt β * r / 2 := by
  rw [Real.sqrt_mul (div_nonneg hβ.le (by norm_num)), Real.sqrt_sq hr,
    Real.sqrt_div hβ.le]
  norm_num
  ring

/-- The original real transport budget is dominated by the nonnegative
budget used in the normalized comparison. Negative input budgets are
retained without introducing an extra hypothesis. -/
theorem distanceExpansion_transport_rescaling (D : ℝ) {β r : ℝ}
    (hβ : 0 < β) (hr : 0 ≤ r) :
    D * r ≤ distanceExpansionTransportBudget D β * Real.sqrt ((β / 4) * r ^ 2) := by
  rw [sqrt_distanceExpansion_quarter_scale hβ hr]
  have hroot : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  change D * r ≤ (2 * |D| / Real.sqrt β) * (Real.sqrt β * r / 2)
  calc
    _ ≤ |D| * r := mul_le_mul_of_nonneg_right (le_abs_self D) hr
    _ = _ := by field_simp

/-- The short-step distance coefficient depends only on the original
n,Y,D,β, with the actual comparison budgets substituted. -/
def distanceExpansionShortBound (n : ℕ) (Y D β : ℝ) : ℝ :=
  shortDistanceExpansionBound n Y (β / 4) ((distanceExpansionTerminalBudget β : ℝ) + 1)
    (distanceExpansionTransportBudget D β) (distanceExpansionTerminalBudget β)

theorem distanceExpansionShortBound_pos (n : ℕ) (Y D : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < distanceExpansionShortBound n Y D β :=
  shortDistanceExpansionBound_pos n Y _ (div_pos hβ (by norm_num)) _ _

/-- The short-step error threshold also depends only on n,Y,D,β. -/
def distanceExpansionShortThreshold (n : ℕ) (Y D β : ℝ) : ℝ :=
  shortDistanceExpansionThreshold n Y (β / 4)
    ((distanceExpansionTerminalBudget β : ℝ) + 1) (3 * β / 4)
      (distanceExpansionTransportBudget D β) (distanceExpansionTerminalBudget β)

theorem distanceExpansionShortThreshold_pos_le (n : ℕ) (Y D : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < distanceExpansionShortThreshold n Y D β ∧
      distanceExpansionShortThreshold n Y D β ≤ β / 8 := by
  have hh := shortDistanceExpansionThreshold_spec n Y
    ((distanceExpansionTerminalBudget β : ℝ) + 1) (3 * β / 4)
    (div_pos hβ (by norm_num : (0 : ℝ) < 4))
    (distanceExpansionTransportBudget D β) (distanceExpansionTerminalBudget β)
  refine ⟨hh.1, ?_⟩
  calc
    _ ≤ (β / 4) / 2 := hh.2.1
    _ = β / 8 := by ring

end RicciFlow.Bamler.Structure
