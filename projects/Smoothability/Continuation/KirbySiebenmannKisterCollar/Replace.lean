import Continuation.KirbySiebenmannKisterCollar.Paste
import Mathlib.Topology.Compactness.Compact

/-! Extending a compactly supported chart replacement to the whole original chart base. -/
noncomputable section
open Set Filter Topology
namespace Smoothability

/-- A full-parameter product chart may be replaced over an open subbase by an embedding
which agrees with it off a compact set. The replacement is installed everywhere on that
subbase and the old full chart remains unchanged off the image of the compact support. -/
theorem exists_openEmbedding_of_compact_replacement {W P E X B : Type*}
    [TopologicalSpace W] [TopologicalSpace P] [T2Space P] [TopologicalSpace E] [TopologicalSpace X]
    (k : W → P) (hk : IsOpenEmbedding k) (π : X → B) (ι : P → B) (hι : Function.Injective ι)
    (f : C(P × E, X)) (hf : IsOpenEmbedding f) (hfp : ∀ z, π (f z) = ι z.1)
    (g : C(W × E, X)) (hg : IsOpenEmbedding g) (hgp : ∀ z, π (g z) = ι (k z.1))
    (N : Set W) (hN : IsCompact N) (he : ∀ w ∉ N, ∀ v, g (w, v) = f (k w, v)) :
    ∃ q : C(P × E, X), IsOpenEmbedding q ∧ (∀ z, π (q z) = ι z.1) ∧
      (∀ p ∉ k '' N, ∀ v, q (p, v) = f (p, v)) ∧ ∀ w v, q (k w, v) = g (w, v) := by
  classical
  let q (z : P × E) := if h : z.1 ∈ range k then g (h.choose, z.2) else f z
  have hright (w : W) (v : E) : q (k w, v) = g (w, v) := by
    have h : k w ∈ range k := ⟨w, rfl⟩
    change (if h' : k w ∈ range k then g (h'.choose, v) else f (k w, v)) = g (w, v)
    rw [dite_eq_left h, hk.injective h.choose_spec]
  have hleft (p : P) (hp : p ∉ k '' N) (v : E) : q (p, v) = f (p, v) := by
    by_cases h : p ∈ range k
    · obtain ⟨w, rfl⟩ := h
      exact (hright w v).trans (he w (fun hw => hp ⟨w, hw, rfl⟩) v)
    · exact dite_eq_right h
  have ho {p : P} (h : p ∉ range k) : p ∉ k '' N := fun ⟨w, _, hw⟩ => h ⟨w, hw⟩
  have hp (z : P × E) : π (q z) = ι z.1 := by
    rcases z with ⟨p, v⟩
    by_cases h : p ∈ range k
    · obtain ⟨w, rfl⟩ := h
      rw [hright, hgp]
    · rw [hleft p (ho h), hfp]
  have hinj : Function.Injective q := by
    rintro ⟨p, x⟩ ⟨p', x'⟩ h
    have hb : p = p' := hι ((hp (p, x)).symm.trans ((congrArg π h).trans (hp (p', x'))))
    subst p'
    by_cases hw : p ∈ range k
    · obtain ⟨w, rfl⟩ := hw
      have hx := hg.injective ((hright w x).symm.trans (h.trans (hright w x')))
      have hv : x = x' := congrArg (fun z : W × E => z.2) hx
      exact Prod.ext rfl hv
    · exact hf.injective ((hleft p (ho hw) x).symm.trans (h.trans (hleft p (ho hw) x')))
  let inc := Prod.map k (@id E)
  have hi : IsOpenEmbedding inc := hk.prodMap .id
  have heq : q ∘ inc = (g : W × E → X) := funext (fun z => hright z.1 z.2)
  have hopen : IsOpen (k '' N)ᶜ := (hN.image hk.continuous).isClosed.isOpen_compl
  have hn (z : P × E) : Filter.map q (𝓝 z) = 𝓝 (q z) := by
    rcases z with ⟨p, v⟩
    by_cases h : p ∈ range k
    · obtain ⟨w, rfl⟩ := h
      change Filter.map q (𝓝 (inc (w, v))) = _
      rw [← hi.map_nhds_eq (w, v), Filter.map_map, heq, hg.map_nhds_eq, hright]
    · have hloc : q =ᶠ[𝓝 (p, v)] f :=
        Filter.mem_of_superset ((hopen.preimage continuous_fst).mem_nhds (ho h))
          (fun w hw => hleft w.1 hw w.2)
      exact (Filter.map_congr hloc).trans
        ((hf.map_nhds_eq (p, v)).trans (congrArg nhds hloc.eq_of_nhds.symm))
  have hc : Continuous q := continuous_iff_continuousAt.mpr (fun z => (hn z).le)
  exact ⟨⟨q, hc⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj
    (isOpenMap_iff_nhds_le.mpr fun z => (hn z).ge), hp, hleft, hright⟩

end Smoothability
