import Mathlib.Topology.Sets.Opens

/-! A point of pairwise disjoint opens determines the member uniquely. -/
open Function TopologicalSpace
namespace IndexTheory.DeRham

theorem eq_of_mem_of_mem_of_pairwiseDisjoint {X ι : Type*} [TopologicalSpace X]
    {U : ι → Opens X} (hU : Pairwise (Disjoint on U)) {x : X} {i j : ι}
    (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
  by_contra hij
  have hx : x ∈ U i ⊓ U j := Opens.mem_inf.mpr ⟨hi, hj⟩
  rw [(hU hij).eq_bot] at hx
  simp at hx

end IndexTheory.DeRham
