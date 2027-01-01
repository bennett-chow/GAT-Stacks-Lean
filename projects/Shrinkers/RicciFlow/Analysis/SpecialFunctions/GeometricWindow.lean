/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-! # An explicit uniform window for geometric scale sequences -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Analysis

/-- A positive integral number of geometric steps, depending only on
the contraction factor and the target ratio. -/
def geometricWindowLength (q η : ℝ) : ℕ := Nat.ceil (Real.logb q η) + 1

theorem geometricWindowLength_pos (q η : ℝ) : 0 < geometricWindowLength q η :=
  Nat.succ_pos _

/-- For 0<q<1 and any positive target, this many steps shrink below it. -/
theorem pow_geometricWindowLength_le {q η : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hη : 0 < η) : q ^ geometricWindowLength q η ≤ η := by
  have hh : Real.logb q η ≤ (geometricWindowLength q η : ℝ) := by
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hr := (Real.logb_le_iff_le_rpow_of_base_lt_one hq.1 hq.2 hη).mp hh
  simpa only [Real.rpow_natCast] using hr

end RicciFlow.Analysis
