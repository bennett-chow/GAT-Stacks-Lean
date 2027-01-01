import Continuation.KirbySiebenmannNeighborhoodTransport.Retarget

/-! Preserve an ambient compact agreement region while updating one filling chart. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

private theorem mem_iff_of_fixed_off {M : Type*} [TopologicalSpace M] (N N' : Opens (M × M))
    (H : N ≃ₜ N') (hproj : ∀ z, (H z).val.1 = z.val.1) (S : Set M)
    (hfix : ∀ z : N, z.val.1 ∉ S → (H z).val = z.val) (y : M) (hy : y ∉ S) (x : M) :
    (y, x) ∈ N' ↔ (y, x) ∈ N := by
  constructor
  · intro hn
    let a := H.symm ⟨(y, x), hn⟩
    have he : (H a).val = (y, x) := congrArg Subtype.val (H.apply_symm_apply _)
    have hb : a.val.1 = y := (hproj a).symm.trans (congrArg Prod.fst he)
    have hx : a.val = (y, x) := (hfix a (hb.symm ▸ hy)).symm.trans he
    exact hx ▸ a.property
  · intro hn
    let a : N := ⟨(y, x), hn⟩
    have he : (H a).val = (y, x) := hfix a hy
    exact he ▸ (H a).property

private theorem compact_restrict {M : Type*} [TopologicalSpace M] (U : Opens M) (K : Set M)
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact ((Subtype.val : U → M) ⁻¹' K) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset
    (show K ⊆ range (Subtype.val : U → M) from fun y hy => ⟨⟨y, hKU hy⟩, rfl⟩)]
  exact hK

/-- The old compact region need not lie in the domain of the current old chart.
Only its compact intersection with a buffer around the new core needs local protection.
Outside the buffer the actual total-space homeomorphism preserves both directions of
whole-fiber incidence. -/
theorem exists_retarget_diagonal_preserving_ambient_core {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M] (N : Opens (M × M))
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (hcN : c.FillsOverBase N)
    (U : Opens M) (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet)
    (K : Set M) (hK : IsCompact K) (hKU : K ⊆ U) (J : Set M) (hJ : IsCompact J)
    (O : Opens M) (hJO : J ⊆ O)
    (hprev : ∀ y ∈ O, ∀ x : M, (y, x) ∈ N ↔ (y, x) ∈ d.chart.source) :
    ∃ N' : Opens (M × M), ∃ H : N ≃ₜ N', (∀ z, (H z).val.1 = z.val.1) ∧
      (∀ y (hy : (y, y) ∈ N), (H ⟨(y, y), hy⟩).val = (y, y)) ∧
      ∃ V : Opens M, K ∪ J ⊆ V ∧ ∀ y ∈ V, ∀ x : M, (y, x) ∈ N' ↔ (y, x) ∈ d.chart.source := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  obtain ⟨C, _, hCc, hKC, hCU⟩ := exists_compact_closed_between hK U.isOpen hKU
  let v : U → M := Subtype.val
  let P : Opens U := ⟨v ⁻¹' interior C, isOpen_interior.preimage continuous_subtype_val⟩
  let A : Opens U := ⟨v ⁻¹' O, O.isOpen.preimage continuous_subtype_val⟩
  have hJU : J ∩ C ⊆ U := fun _ hy => hCU hy.2
  obtain ⟨S, _, hSP, V, hV, N', H, hb, hdiag, hfix, htarget, _⟩ :=
    exists_retarget_diagonal_neighborhood N c d hcN U hc hd A (v ⁻¹' (J ∩ C))
      (compact_restrict U _ (hJ.inter_right hCc) hJU) (fun _ hy => hJO hy.1)
      (fun y hy => hprev y.val hy) P (v ⁻¹' K) (compact_restrict U K hK hKU) (fun _ hy => hKC hy)
  let V' : Opens M := ⟨v '' V, U.isOpenEmbedding'.isOpenMap _ V.isOpen⟩
  let W : Opens M := ⟨(O : Set M) ∩ Cᶜ, O.isOpen.inter hCc.isOpen_compl⟩
  refine ⟨N', H, hb, hdiag, V' ⊔ W, ?_, ?_⟩
  · intro y hy
    rcases hy with hk | hj
    · let w : U := ⟨y, hKU hk⟩
      exact Or.inl ⟨w, hV (Or.inl hk), rfl⟩
    · by_cases h : y ∈ C
      · let w : U := ⟨y, hCU h⟩
        exact Or.inl ⟨w, hV (Or.inr ⟨hj, h⟩), rfl⟩
      · exact Or.inr ⟨hJO hj, h⟩
  · intro y hy x
    rcases (show y ∈ V' ∨ y ∈ W from hy) with hv | hw
    · obtain ⟨w, hw, rfl⟩ := hv
      exact htarget w hw x
    · have hs : y ∉ v '' S := by
        rintro ⟨w, hws, rfl⟩
        exact hw.2 (interior_subset (hSP hws))
      exact (mem_iff_of_fixed_off N N' H hb (v '' S) hfix y hs x).trans (hprev y hw.1 x)

end Smoothability
