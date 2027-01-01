/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # A time slice bounded by an integral average -/

set_option autoImplicit false
open Set MeasureTheory

namespace RicciFlow.Analysis.Calculus

/-- A continuous function with bounded average has a slice below the
same bound. Neither the function nor its upper bound must be nonnegative. -/
theorem exists_time_le_of_integral_le_mul {a b C : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hbound : (∫ t in a..b, F t) ≤ (b - a) * C) :
    ∃ t ∈ Icc a b, F t ≤ C := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hF
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (show IntervalIntegrable (fun _ : ℝ => F t) volume a b from intervalIntegrable_const)
    (hF.intervalIntegrable_of_Icc hab.le) (fun r hr => hmin hr)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  refine ⟨t, ht, ?_⟩
  nlinarith only [hi, hbound, hab]

end RicciFlow.Analysis.Calculus
