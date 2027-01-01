/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Uniform positive powers near the identity in a compact group

Mathlib supplies recurrence of the powers of each element. Compactness and
continuity of each fixed power give one finite return bound for every element.
The bound depends on the group and the prescribed identity neighborhood.
-/

open Set Filter
open scoped Topology

namespace TopologicalGroup
variable {G : Type*} [Group G] [TopologicalSpace G]
  [CompactSpace G] [IsTopologicalGroup G]

/-- Every element of a compact topological group has a positive power in an
identity neighborhood, with a bound uniform over all elements. -/
theorem exists_uniform_positive_pow_mem {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : G, ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ a ^ k ∈ U := by
  classical
  obtain ⟨V, hVU, hV, h1⟩ := mem_nhds_iff.mp hU
  have hcover : (univ : Set G) ⊆ ⋃ n : ℕ, {a : G | a ^ (n + 1) ∈ V} := by
    intro a _
    obtain ⟨k, hk, hka⟩ := Filter.frequently_atTop.mp
      ((mapClusterPt_one_atTop_pow a).frequently (hV.mem_nhds h1)) 1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact mem_iUnion.mpr ⟨n, hka⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ => {a : G | a ^ (n + 1) ∈ V})
    (fun n => hV.preimage (continuous_id.pow (n + 1))) hcover
  refine ⟨s.sup id + 1, by omega, ?_⟩
  intro a
  obtain ⟨n, hn, hna⟩ := mem_iUnion₂.mp (hs (mem_univ a))
  refine ⟨n + 1, by omega, ?_, hVU hna⟩
  exact Nat.add_le_add_right (Finset.le_sup (f := id) hn) 1

end TopologicalGroup
