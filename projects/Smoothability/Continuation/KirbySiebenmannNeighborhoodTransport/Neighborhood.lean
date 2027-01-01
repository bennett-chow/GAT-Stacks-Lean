import Continuation.KirbySiebenmannNeighborhoodTransport.Paste
import Continuation.KirbySiebenmannNeighborhoodTransport.Coordinates

/-! Replace a full chart in an actual open total neighborhood over its original base. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability

/-- A change of full chart with compact base support induces a genuine homeomorphism of
the old total neighborhood onto an open neighborhood in the same original total space.
The new chart fills that neighborhood over its entire old base. All section points
are fixed, the original projection is preserved, and every point outside the support
is fixed as a point of the ambient total space. -/
theorem exists_replacement_neighborhood_homeomorph {B X E : Type*}
    [TopologicalSpace B] [T2Space B] [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    (s : C(B, X)) (π : C(X, B)) (hsec : ∀ y, π (s y) = y) (N : Opens X)
    (c d : TopologicalMicrobundleChart E s π) (hc : c.FillsOverBase N)
    (hd : d.baseSet = c.baseSet) (K : Set c.baseSet) (hK : IsCompact K)
    (he : ∀ y ∉ K, ∀ v, d.chart.symm (y.val, v) = c.chart.symm (y.val, v)) :
    ∃ N' : Opens X, ∃ H : N ≃ₜ N', (∀ z, π (H z).val = π z.val) ∧
      (∀ y (hy : s y ∈ N), (H ⟨s y, hy⟩).val = s y) ∧
      (∀ z : N, π z.val ∉ (Subtype.val : c.baseSet → B) '' K → (H z).val = z.val) ∧
      d.FillsOverBase N' := by
  let old := c.inverseOnBase c.baseSet le_rfl
  let new := d.inverseOnBase c.baseSet hd.symm.le
  let p : C(N, B) := ⟨fun z => π z.val, π.continuous.comp continuous_subtype_val⟩
  have hfill : c.chart.source = (N : Set X) ∩ π ⁻¹' (c.baseSet : Set B) := hc
  have holdN (z : c.baseSet × E) : old z ∈ N := by
    have ht : old z ∈ (N : Set X) ∩ π ⁻¹' (c.baseSet : Set B) :=
      hfill ▸ c.inverseOnBase_mem_source c.baseSet le_rfl z
    exact ht.1
  let k (z : c.baseSet × E) : N := ⟨old z, holdN z⟩
  have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k N.isOpenEmbedding'
    (c.isOpenEmbedding_inverseOnBase _ _)
  have hkp (z : c.baseSet × E) : p (k z) = z.1.val := c.projection_inverseOnBase _ _ z
  have hnp (z : c.baseSet × E) : π (new z) = z.1.val := d.projection_inverseOnBase _ _ z
  have hfull (z : N) (hb : p z ∈ c.baseSet) : z ∈ range k := by
    have hx : z.val ∈ c.chart.source := hfill.symm ▸ ⟨z.property, hb⟩
    obtain ⟨w, hw⟩ := (c.range_inverseOnBase_of_base_eq _ rfl).symm ▸ hx
    exact ⟨w, Subtype.ext hw⟩
  let S : Set B := (Subtype.val : c.baseSet → B) '' K
  have hS : IsClosed S := (hK.image continuous_subtype_val).isClosed
  have hSB : S ⊆ c.baseSet := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  obtain ⟨F, hF, hp, hout, hin⟩ := exists_openEmbedding_replacing_open_piece k hk p π
    (ContinuousMap.subtypeVal (N : Set X)) N.isOpenEmbedding' (fun _ => rfl)
    new (d.isOpenEmbedding_inverseOnBase _ _) (fun z => (hnp z).trans (hkp z).symm)
    S hS (fun z hz => hfull z (hSB hz)) (fun z hz => he z.1
      (fun hu => hz ((hkp z).symm ▸ ⟨z.1, hu, rfl⟩)) z.2)
  let N' : Opens X := ⟨range F, hF.isOpen_range⟩
  let H : N ≃ₜ N' := hF.isEmbedding.toHomeomorph
  refine ⟨N', H, hp, ?_, hout, ?_⟩
  · intro y hy
    by_cases hyc : y ∈ c.baseSet
    · let w : c.baseSet := ⟨y, hyc⟩
      have h0 : k (w, 0) = ⟨s y, hy⟩ := Subtype.ext (c.inverseOnBase_zero _ _ w)
      exact (congrArg F h0).symm.trans ((hin (w, 0)).trans (d.inverseOnBase_zero _ _ w))
    · apply hout
      change π (s y) ∉ S
      rw [hsec]
      exact fun h => hyc (hSB h)
  · change d.chart.source = (N' : Set X) ∩ π ⁻¹' (d.baseSet : Set B)
    have hnew : range new = d.chart.source := d.range_inverseOnBase_of_base_eq _ hd.symm
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := hnew.symm ▸ hx
      exact ⟨⟨k w, (hin w).trans hw⟩, d.projection_mem_base_of_source hx⟩
    · rintro ⟨⟨z, rfl⟩, hb⟩
      have hzc : p z ∈ c.baseSet := hd ▸ (hp z ▸ hb)
      obtain ⟨w, rfl⟩ := hfull z hzc
      exact hnew ▸ ⟨w, (hin w).symm⟩

end Smoothability
