import Mathlib.Geometry.Manifold.HasGroupoid

open Set OpenPartialHomeomorph

namespace Homeomorph

variable {H M N : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [TopologicalSpace N] {G : StructureGroupoid H} [ClosedUnderRestriction G]

private theorem mem_trans_of_inverse (e : M ≃ₜ N)
    (c c' : OpenPartialHomeomorph M H)
    (a : OpenPartialHomeomorph M N) (b : OpenPartialHomeomorph N M)
    (ha : (a : M → N) = e) (hb : (b.symm : M → N) = e)
    (hc : c.symm.trans c' ∈ G) :
    c.symm.trans (a.trans (b.trans c')) ∈ G := by
  let t := c.symm.trans (a.trans (b.trans c'))
  have hcancel (x : M) (hx : a x ∈ b.source) : b (a x) = x := by
    apply e.injective
    simpa only [ha, hb] using b.left_inv hx
  have hsub : t.source ⊆ (c.symm.trans c').source := by
    intro x hx
    change x ∈ c.target ∧ c.symm x ∈ a.source ∧
      a (c.symm x) ∈ b.source ∧ b (a (c.symm x)) ∈ c'.source at hx
    change x ∈ c.target ∧ c.symm x ∈ c'.source
    exact ⟨hx.1, hcancel (c.symm x) hx.2.2.1 ▸ hx.2.2.2⟩
  refine G.mem_of_eqOnSource (closedUnderRestriction' hc t.open_source) ?_
  constructor
  · rw [(c.symm.trans c').restr_source' t.source t.open_source,
      inter_eq_right.mpr hsub]
  · intro x hx
    change x ∈ c.target ∧ c.symm x ∈ a.source ∧
      a (c.symm x) ∈ b.source ∧ b (a (c.symm x)) ∈ c'.source at hx
    change c' (b (a (c.symm x))) = c' (c.symm x)
    exact congrArg c' (hcancel (c.symm x) hx.2.2.1)

variable [ChartedSpace H M] [HasGroupoid M G]

theorem has_groupoid (e : M ≃ₜ N) :
    @HasGroupoid H _ N _ e.chartedSpace G := by
  let := e.chartedSpace (H := H)
  refine ⟨?_⟩
  rintro c c' ⟨x, rfl⟩ ⟨y, rfl⟩
  rw [trans_symm_eq_symm_trans_symm, trans_assoc]
  exact mem_trans_of_inverse e _ _ _ _
    (e.isLocalHomeomorph.localInverseAt_symm _) (e.isLocalHomeomorph.localInverseAt_symm _)
    (G.compatible (chart_mem_atlas H _) (chart_mem_atlas H _))

noncomputable def structomorph (e : M ≃ₜ N) :
    @Structomorph H _ G M N _ _ _ e.chartedSpace := by
  letI := e.chartedSpace (H := H)
  refine { toHomeomorph := e, mem_groupoid := ?_ }
  rintro c c' hc ⟨y, rfl⟩
  exact mem_trans_of_inverse e _ _ _ _ rfl (e.isLocalHomeomorph.localInverseAt_symm _)
    (G.compatible hc (chart_mem_atlas H _))

@[simp]
theorem structomorph_toHomeomorph (e : M ≃ₜ N) :
    letI := e.chartedSpace (H := H)
    (e.structomorph (G := G)).toHomeomorph = e := rfl

end Homeomorph
