/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ExplicitDistanceExpansionBudgets

/-! # Dimension-independent upper bounds for the literal explicit iteration threshold -/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- The literal finite minimum never exceeds its initial budget, in every dimension. -/
theorem explicitDistanceExpansionIteratedThreshold_le (n : ℕ) (Y D β : ℝ) (N : ℕ) :
    explicitDistanceExpansionIteratedThreshold n Y D β N ≤ β / 8 := by
  induction N with
  | zero => exact le_rfl
  | succ N ih => exact (min_le_left _ _).trans ih

end RicciFlow.Bamler.Structure
