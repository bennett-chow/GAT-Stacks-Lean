/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The calibrated age-weighted potential of a distinguished density -/
namespace RicciFlow.VolumeDichotomy

/-- At time `t < 0` and density `v > 0`, this is backward age times the normalized
potential with the physical Nash anchor `W` subtracted. -/
noncomputable def ageWeightedClockPotentialValue (n : ℕ) (W t v : ℝ) : ℝ :=
  (0-t) * (-Real.log v - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0-t)) - W)

end RicciFlow.VolumeDichotomy
