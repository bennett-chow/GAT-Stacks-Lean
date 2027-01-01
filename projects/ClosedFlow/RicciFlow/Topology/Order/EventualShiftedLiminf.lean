/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.ShiftedLiminf

/-! # Eventual shifted entropy squeezes

A finite exceptional prefix does not change convergence forced by an extended
nonnegative lower limit and an eventual matching real upper bound.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ENNReal

namespace Filter

/-- An extended shifted lower limit and a matching eventual upper bound force
real convergence. Both sign and upper bounds need hold only eventually. -/
theorem tendsto_of_ofReal_add_le_liminf_of_eventually_le
    {a C : ℝ} {b : ℕ → ℝ}
    (hb : ∀ᶠ i in atTop, 0 ≤ b i + C)
    (hlim : ENNReal.ofReal (a + C) ≤
      liminf (fun i => ENNReal.ofReal (b i + C)) atTop)
    (hu : ∀ᶠ i in atTop, b i ≤ a) : Tendsto b atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_cases hrc : 0 ≤ r + C
    · have hac : 0 < a + C := by linarith
      have hh : ENNReal.ofReal (r + C) < ENNReal.ofReal (a + C) :=
        (ENNReal.ofReal_lt_ofReal_iff hac).mpr (by linarith)
      filter_upwards [eventually_lt_of_lt_liminf (hh.trans_le hlim)] with i hi
      have hi' : r + C < b i + C :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hrc).mp hi
      linarith
    · exact hb.mono fun i hi => by linarith
  · intro r hr
    exact hu.mono fun i hi => hi.trans_lt hr

end Filter
