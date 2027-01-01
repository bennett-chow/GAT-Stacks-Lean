import Continuation.KirbySiebenmannE8PlumbingHomology.Overlap

/-! In the native E₈ order, every new block meets the earlier union along one edge. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability.EightPlumbing
open TauCeti

def initialBlocks (n : ℕ) : Opens Plumbing := ⨆ i : Fin 8, ⨆ (_ : i.val < n), enlargedBlock i

theorem mem_prefix (n : ℕ) (x : Plumbing) : x ∈ initialBlocks n ↔
    ∃ i : Fin 8, i.val < n ∧ x ∈ enlargedBlock i := by
  simp [initialBlocks]

theorem prefix_one : initialBlocks 1 = enlargedBlock 0 := by
  ext x
  change x ∈ initialBlocks 1 ↔ x ∈ enlargedBlock 0
  rw [mem_prefix]
  constructor
  · rintro ⟨i, hi, hx⟩
    have he : i = 0 := Fin.ext (by omega)
    exact he ▸ hx
  · intro hx
    exact ⟨0, by decide, hx⟩

theorem prefix_step (k : Fin 8) :
    initialBlocks k.val ⊔ enlargedBlock k = initialBlocks (k.val + 1) := by
  ext x
  change (x ∈ initialBlocks k.val ∨ x ∈ enlargedBlock k) ↔ x ∈ initialBlocks (k.val + 1)
  rw [mem_prefix, mem_prefix]
  constructor
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, by omega, hx⟩
    · exact ⟨k, by omega, hx⟩
  · rintro ⟨i, hi, hx⟩
    by_cases hk : i.val < k.val
    · exact Or.inl ⟨i, hk, hx⟩
    · exact Or.inr ((Fin.ext (by omega : i.val = k.val)) ▸ hx)

theorem prefix_final : initialBlocks 8 = ⊤ := by
  apply eq_top_iff.mpr
  intro p _
  have hm : p ∈ ⋃ i : Fin 8, (enlargedBlock i : Set Plumbing) := enlargedBlock_cover.symm ▸ trivial
  obtain ⟨i, h⟩ := mem_iUnion.mp hm
  exact (mem_prefix _ _).mpr ⟨i, i.isLt, h⟩

private theorem earlier_neighbor : ∀ k : Fin 8, 0 < k.val → ∃ j : Fin 8,
    j.val < k.val ∧ e8Plumbing.toSimpleGraph.Adj j k ∧
    ∀ l : Fin 8, l.val < k.val → e8Plumbing.toSimpleGraph.Adj l k → l = j := by decide

theorem contractible_prefix_overlap (k : Fin 8) (hk : 0 < k.val) :
    ContractibleSpace ↥(initialBlocks k.val ⊓ enlargedBlock k) := by
  obtain ⟨j, hjk, ha, hu⟩ := earlier_neighbor k hk
  let : ContractibleSpace (Overlap j k) := contractibleSpace_overlap ha
  have he : initialBlocks k.val ⊓ enlargedBlock k = enlargedBlock j ⊓ enlargedBlock k := by
    ext p
    change (p ∈ initialBlocks k.val ∧ p ∈ enlargedBlock k) ↔
      p ∈ enlargedBlock j ∧ p ∈ enlargedBlock k
    rw [mem_prefix]
    constructor
    · rintro ⟨⟨l, hl, hp⟩, hpk⟩
      by_contra hn
      have hlj : ¬e8Plumbing.toSimpleGraph.Adj l k := by
        intro h
        exact hn ⟨hu l hl h ▸ hp, hpk⟩
      exact (disjoint_left.mp (disjoint_enlargedBlock_of_nonedge
        (show l ≠ k from fun h => (Nat.ne_of_lt hl) (congrArg Fin.val h)) hlj)) hp hpk
    · rintro ⟨hp, hpk⟩
      exact ⟨⟨j, hjk, hp⟩, hpk⟩
  rw [he]
  infer_instance

end Smoothability.EightPlumbing
