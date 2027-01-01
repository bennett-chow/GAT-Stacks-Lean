/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

/-! Actual near-maximal positive radii without supremum attainment. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Set

/-- Nonempty bounded positive sets retreating to zero admit actual members
tending to zero for which every doubled or larger radius is outside the set.
Neither closedness nor attainment of the supremum is assumed. -/
theorem exists_tendsto_zero_mem_with_doubled_exclusion
    (S : ℕ → Set ℝ) (hS : ∀ i, (S i).Nonempty)
    (hbound : ∀ i, BddAbove (S i)) (hpos : ∀ i, S i ⊆ Ioi 0)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, S i ⊆ Iio ε) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i ∧ r i ∈ S i) ∧
      Tendsto r atTop (𝓝 0) ∧ ∀ i t, 2 * r i ≤ t → t ∉ S i := by
  have hex (i : ℕ) : ∃ r ∈ S i, sSup (S i) / 2 < r := by
    obtain ⟨t, ht⟩ := hS i
    have hs : 0 < sSup (S i) := (hpos i ht).trans_le (le_csSup (hbound i) ht)
    exact exists_lt_of_lt_csSup (hS i) (half_lt_self hs)
  choose r hr hnear using hex
  refine ⟨r, fun i => ⟨hpos i (hr i), hr i⟩, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos i (hr i))]
    exact hi (hr i)
  · intro i t hrt ht
    have hb : t ≤ sSup (S i) := le_csSup (hbound i) ht
    linarith [hnear i]
end Set
