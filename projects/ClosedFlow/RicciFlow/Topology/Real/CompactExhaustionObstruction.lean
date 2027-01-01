/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
/-! # A precise obstruction to compact exhaustion away from countable times -/
open Set Filter TopologicalSpace
open scoped Topology
namespace Set

/-- Every countable real set is meagre. -/
theorem Countable.isMeagre_real {Q : Set ℝ} (hQ : Q.Countable) : IsMeagre Q := by
  simpa using isMeagre_biUnion hQ (f := fun x : ℝ => {x}) (fun x _ =>
    (isClosed_singleton.isNowhereDense_iff.mpr (by simp)).isMeagre)

/-- Every compact real set avoiding a dense set is nowhere dense. -/
theorem IsCompact.isNowhereDense_of_subset_compl_dense {K Q : Set ℝ}
    (hK : IsCompact K) (hQ : Dense Q) (hKQ : K ⊆ Qᶜ) : IsNowhereDense K := by
  apply hK.isClosed.isNowhereDense_iff.mpr
  apply interior_eq_empty_iff_dense_compl.mpr
  exact hQ.mono fun x hx h => hKQ h hx

/-- Countably many compact sets avoiding a countable dense set cannot cover
its complement in any nonempty open real set. This diagnoses an exhaustion
proof step; it does not refute metric-flow compactness. -/
theorem not_sdiff_subset_iUnion_compact_of_countable_dense {U Q : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hc : Q.Countable) (hd : Dense Q)
    (K : ℕ → Set ℝ) (hK : ∀ n, IsCompact (K n)) (hKQ : ∀ n, K n ⊆ Qᶜ) :
    ¬ U \ Q ⊆ ⋃ n, K n := by
  intro hcover
  have hm : IsMeagre (⋃ n, K n) := isMeagre_iUnion fun n =>
    ((hK n).isNowhereDense_of_subset_compl_dense hd (hKQ n)).isMeagre
  apply not_isMeagre_of_isOpen hU hne
  apply (hc.isMeagre_real.union hm).mono
  intro t ht
  by_cases hq : t ∈ Q
  · exact Or.inl hq
  · exact Or.inr (hcover ⟨ht,hq⟩)
end Set
