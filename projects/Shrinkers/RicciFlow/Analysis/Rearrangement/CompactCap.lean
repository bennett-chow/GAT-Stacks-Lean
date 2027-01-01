/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A produced scalar cap with nonempty positive strict superlevels -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Rearrangement

/-- A continuous compactly supported real function has a nonnegative upper
cap with every smaller positive strict superlevel nonempty. The construction
also covers an empty source and the zero function. -/
theorem exists_nonneg_upper_level_cap {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ x, f x ≤ A) ∧ ∀ s ∈ Ioo 0 A, ∃ x, s < f x := by
  let S : Set ℝ := range f ∪ {0}
  have hS : S.Nonempty := ⟨0, Or.inr (mem_singleton 0)⟩
  have hb : BddAbove S :=
    (hf.bddAbove_range_of_hasCompactSupport hc).union bddAbove_singleton
  refine ⟨sSup S, le_csSup hb (Or.inr (mem_singleton 0)), ?_, ?_⟩
  · intro x
    exact le_csSup hb (Or.inl (mem_range_self x))
  · intro s hs
    obtain ⟨y, hy, hsy⟩ := exists_lt_of_lt_csSup hS hs.2
    rcases hy with ⟨x, rfl⟩ | hy
    · exact ⟨x, hsy⟩
    · exact False.elim ((not_lt_of_ge hs.1.le) (hy ▸ hsy))

end RicciFlow.Analysis.Rearrangement
