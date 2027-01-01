/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Data.Set.Finite.Basic
/-! # Total boundedness from close pairs in every sequence -/
open Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace EMetric
universe u
/-- A subset of a pseudoextended metric space is totally bounded if every
sequence in it contains two distinct-index terms arbitrarily close. -/
theorem totallyBounded_of_sequence_close_pair
    {X : Type u} [PseudoEMetricSpace X] {S : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ S) → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ i j : ℕ, i < j ∧ edist (u i) (u j) < ε) : TotallyBounded S := by
  apply EMetric.totallyBounded_iff.mpr
  intro ε hε
  by_contra hn
  have hfin : ∀ t : Set X, t.Finite → ∃ x, x ∈ S ∧ ∀ y ∈ t, ¬ edist x y < ε := by
    simpa only [not_exists, not_and, not_subset, mem_iUnion₂, not_exists, exists_prop,
      Metric.mem_eball] using hn
  obtain ⟨u,hu⟩ := seq_of_forall_finite_exists hfin
  have huS : ∀ n, u n ∈ S := fun n => (hu n).1
  obtain ⟨i,j,hij,hclose⟩ := h u huS ε hε
  exact (hu j).2 (u i) ⟨i,hij,rfl⟩ (by simpa only [edist_comm] using hclose)
end EMetric
