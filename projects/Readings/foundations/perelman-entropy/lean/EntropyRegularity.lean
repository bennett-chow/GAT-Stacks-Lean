/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Two comparisons for entropy regularity

The probabilities and the two heat estimates in the first comparison are inputs.
The second comparison takes the derivative identity and monotonicity as inputs.
Neither theorem assumes a Ricci flow.
-/

namespace RicciFlow.Bamler

open Set

/-- If an event has probability at least one half for the first law, the
binary entropy inequality bounds its probability for the second law from below.
The last two hypotheses transfer the resulting estimate to a deficit. -/
-- BEGIN READER transfer_of_event_cost
theorem transfer_of_event_cost {p q J a m c x δ : ℝ}
    (hp : 1 / 2 ≤ p) (hq : 0 < q) (hq' : q ≤ 1)
    (hcost : p * (-Real.log q) - Real.log 2 ≤ J)
    (hmass : q * (m - a) ≤ δ) (hstep : x ≤ m + c) (hδ : 0 ≤ δ) :
    x ≤ c + a + 4 * Real.exp (2 * J) * δ := by
  have hl : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq.le hq')
  have hlog : -Real.log q ≤ 2 * J + (Real.log 2 + Real.log 2) := by
    linarith [mul_le_mul_of_nonneg_right hp hl]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log hq, Real.exp_add, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  have hb : q⁻¹ ≤ 4 * Real.exp (2 * J) := by linarith
  have hma : m - a ≤ q⁻¹ * δ := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hq).mpr (by rwa [mul_comm])
  linarith [hma.trans (mul_le_mul_of_nonneg_right hb hδ)]
-- END READER transfer_of_event_cost

/-- A bound at a longer lag controls the decreasing derivative of the
age-weighted entropy at the shorter lag. No endpoint derivative is needed. -/
-- BEGIN READER entropy_derivative_lower_bound
theorem entropy_derivative_lower_bound {a b : ℝ} (N W : ℝ → ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hn : N a ≤ 0)
    (hc : ContinuousOn (fun t => t * N t) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun u => u * N u) (W t) t)
    (hw : AntitoneOn W (Icc a b)) :
    b * N b / (b - a) ≤ W a := by
  obtain ⟨t, ht, h⟩ :=
    exists_hasDerivAt_eq_slope (fun u => u * N u) W hab hc hd
  have ht' := hw (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht) ht.1.le
  rw [h] at ht'
  apply le_trans _ ht'
  exact div_le_div_of_nonneg_right
    (by linarith [mul_nonpos_of_nonneg_of_nonpos ha hn])
    (sub_nonneg.mpr hab.le)
-- END READER entropy_derivative_lower_bound

end RicciFlow.Bamler
