import Continuation.KirbySiebenmannE8PlumbingHomology.Pieces

/-! Continuous descent from the closed vertex and collar charts of an enlarged block. -/
noncomputable section
open Set Topology
namespace Smoothability.EightPlumbing
open Kummer TauCeti

abbrev Neighbor (i : Fin 8) := {j : Fin 8 // e8Plumbing.toSimpleGraph.Adj i j}
abbrev PieceDomain (i : Fin 8) := DiskBundle ⊕ (Neighbor i × (CollarDisk × UnitDisk))

def pieceMap (i : Fin 8) : C(PieceDomain i, enlargedBlock i) where
  toFun := Sum.elim (central i) (fun z => peripheral z.1.property z.2)
  continuous_toFun := continuous_sum_dom.mpr ⟨(central i).continuous,
    continuous_prod_of_discrete_left.mpr (fun j => (peripheral j.property).continuous)⟩

/-- The presentation by one entire named block and its neighboring collar charts gives
the original subspace topology of the enlarged open set. -/
theorem isQuotientMap_pieceMap (i : Fin 8) : IsQuotientMap (pieceMap i) := by
  have hsurj : Function.Surjective (pieceMap i) := by
    intro x
    rcases enlarged_pieces_cover i x with ⟨v, hv⟩ | ⟨j, ha, z, hz⟩
    · exact ⟨Sum.inl v, hv⟩
    · exact ⟨Sum.inr (⟨j, ha⟩, z), hz⟩
  have hclosed : IsClosedMap (pieceMap i) := by
    intro A hA
    have he : pieceMap i '' A = central i '' (Sum.inl ⁻¹' A) ∪
        ⋃ j : Neighbor i, peripheral j.property '' ((fun z => Sum.inr (j, z)) ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases z with z | ⟨j, z⟩
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr (mem_iUnion.mpr ⟨j, z, hz, rfl⟩)
      · rintro (⟨z, hz, rfl⟩ | h)
        · exact ⟨Sum.inl z, hz, rfl⟩
        · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp h
          exact ⟨Sum.inr (j, z), hz, rfl⟩
    rw [he]
    exact ((isClosedEmbedding_central i).isClosedMap _ (hA.preimage continuous_inl)).union
      (isClosed_iUnion_of_finite fun j => (isClosedEmbedding_peripheral j.property).isClosedMap _
        (hA.preimage (continuous_inr.comp (continuous_const.prodMk continuous_id))))
  exact hclosed.isQuotientMap (pieceMap i).continuous hsurj

/-- Different neighbor collars in one enlarged block are disjoint, including their boundaries. -/
theorem peripheral_index {i j k : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (b : e8Plumbing.toSimpleGraph.Adj i k) (z w : CollarDisk × UnitDisk)
    (he : peripheral a z = peripheral b w) : j = k := by
  by_contra h
  have hh := congrArg (fun p : enlargedBlock i => p.val) he
  obtain ⟨_, t, ht, _⟩ := (block_eq_iff h _ _).mp hh
  have hm : resolutionBase (collarWindow i z).val ∈ collarBase i :=
    collarWindow_base_mem i z
  have hk : resolutionBase (collarWindow i z).val ∈ collarBase k :=
    ht.symm ▸ window_base_mem_collar k t
  exact b.ne (collarBase_index hm hk)

end Smoothability.EightPlumbing
