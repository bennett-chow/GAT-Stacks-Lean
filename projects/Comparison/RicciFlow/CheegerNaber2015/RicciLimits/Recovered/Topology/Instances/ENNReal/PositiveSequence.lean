/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-! A positive eventual bound extends across a finite prefix. -/

open Filter
open scoped ENNReal
namespace ENNReal

/-- A pointwise positive sequence with an eventual uniform positive lower bound
has such a bound at every index; finitely many initial terms may shrink it. -/
theorem exists_pos_real_le_of_eventually {u : ℕ → ℝ≥0∞}
    (hu : ∀ n, 0 < u n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, ENNReal.ofReal c ≤ u n) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, ENNReal.ofReal a ≤ u n := by
  have hf : ∀ N : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ n < N, ENNReal.ofReal a ≤ u n := by
    intro N
    induction N with
    | zero => exact ⟨1, zero_lt_one, by omega⟩
    | succ N ih =>
      obtain ⟨a, ha, hna⟩ := ih
      obtain ⟨b, hb, hbu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hu N)
      have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
      refine ⟨min a b, lt_min ha hb', fun n hn => ?_⟩
      by_cases hnN : n < N
      · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hna n hnN)
      · have hnN : n = N := by omega
        subst n
        exact (ENNReal.ofReal_le_ofReal (min_le_right a (b : ℝ))).trans
          (by simpa only [ENNReal.ofReal_coe_nnreal] using hbu.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨a, ha, hna⟩ := hf N
  refine ⟨min a c, lt_min ha hc, fun n => ?_⟩
  by_cases hn : n < N
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hna n hn)
  · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (hN n (by omega))
end ENNReal
