import Continuation.KirbySiebenmannNeighborhoodTransport.Neighborhood
import Continuation.KirbySiebenmannKisterCollar.NativeChart

/-! Transport every earlier full-fiber chart on its same original base domain. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability

/-- Every old chart filling a neighborhood transports to a chart filling the new one
over exactly the same prescribed base. Its whole inverse coordinate map is carried
by the actual total-space homeomorphism. -/
theorem exists_transport_full_neighborhood_chart {B X E : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    (s : C(B, X)) (π : C(X, B)) (N N' : Opens X) (H : N ≃ₜ N')
    (hπ : ∀ z, π (H z).val = π z.val) (hs : ∀ y (hy : s y ∈ N), (H ⟨s y, hy⟩).val = s y)
    (c : TopologicalMicrobundleChart E s π) (hc : c.FillsOverBase N) :
    ∃ d : TopologicalMicrobundleChart E s π, d.baseSet = c.baseSet ∧ d.FillsOverBase N' ∧
      ∀ (y : c.baseSet) v, ∃ z : N, z.val = c.chart.symm (y.val, v) ∧
        d.chart.symm (y.val, v) = (H z).val := by
  have hfill : c.chart.source = (N : Set X) ∩ π ⁻¹' (c.baseSet : Set B) := hc
  cases isEmpty_or_nonempty c.baseSet with
  | inl h =>
    let := h
    have hem : (c.baseSet : Set B) = ∅ :=
      eq_empty_of_forall_notMem fun b hb => isEmptyElim (⟨b, hb⟩ : c.baseSet)
    refine ⟨c, rfl, ?_, fun y => isEmptyElim y⟩
    change c.chart.source = (N' : Set X) ∩ π ⁻¹' (c.baseSet : Set B)
    rw [hfill, hem, preimage_empty, inter_empty, inter_empty]
  | inr h =>
    let := h
    let old := c.inverseOnBase c.baseSet le_rfl
    have ho (z : c.baseSet × E) : old z ∈ N := by
      have ht : old z ∈ (N : Set X) ∩ π ⁻¹' (c.baseSet : Set B) :=
        hfill ▸ c.inverseOnBase_mem_source c.baseSet le_rfl z
      exact ht.1
    let k (z : c.baseSet × E) : N := ⟨old z, ho z⟩
    have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k N.isOpenEmbedding'
      (c.isOpenEmbedding_inverseOnBase _ _)
    let q : C(c.baseSet × E, X) := ⟨fun z => (H (k z)).val,
      continuous_subtype_val.comp (H.continuous.comp hk.continuous)⟩
    have hq : IsOpenEmbedding q := N'.isOpenEmbedding'.comp (H.isOpenEmbedding.comp hk)
    have hqp (z : c.baseSet × E) : π (q z) = z.1.val :=
      (hπ (k z)).trans (c.projection_inverseOnBase _ _ z)
    have hq0 (y : c.baseSet) : q (y, 0) = s y.val := by
      have he0 : old (y, 0) = s y.val := c.inverseOnBase_zero _ _ y
      have hmem : s y.val ∈ N := he0 ▸ ho (y, 0)
      have he : k (y, 0) = ⟨s y.val, hmem⟩ := Subtype.ext he0
      exact (congrArg (fun z : N => (H z).val) he).trans (hs y.val hmem)
    obtain ⟨d, hdb, hsrc, hcoord⟩ := TopologicalMicrobundleChart.exists_of_open_parametrization
      s π c.baseSet q hq hqp hq0
    refine ⟨d, hdb, ?_, fun y v => ⟨k (y, v), rfl, hcoord y v⟩⟩
    change d.chart.source = (N' : Set X) ∩ π ⁻¹' (d.baseSet : Set B)
    rw [hsrc, hdb]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(H (k z)).property, ?_⟩
      change π (q z) ∈ c.baseSet
      rw [hqp]
      exact z.1.property
    · rintro ⟨hx, hb⟩
      let y := H.symm ⟨x, hx⟩
      have hy : H y = ⟨x, hx⟩ := H.apply_symm_apply _
      have hval : (H y).val = x := congrArg Subtype.val hy
      have hyb : π y.val ∈ c.baseSet := by
        rw [← hπ y, hval]
        exact hb
      have hsrc' : y.val ∈ c.chart.source := hfill.symm ▸ ⟨y.property, hyb⟩
      obtain ⟨w, hw⟩ := (c.range_inverseOnBase_of_base_eq _ rfl).symm ▸ hsrc'
      have he : k w = y := Subtype.ext hw
      exact ⟨w, (congrArg (fun z : N => (H z).val) he).trans hval⟩

end Smoothability
