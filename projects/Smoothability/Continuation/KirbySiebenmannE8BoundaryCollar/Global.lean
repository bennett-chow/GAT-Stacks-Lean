import Continuation.KirbySiebenmannE8BoundaryCollar.Local

/-! The actual compact E₈ plumbing admits one global open boundary collar. -/
noncomputable section
open Set Topology
namespace Smoothability.EightPlumbing
open TauCeti

/-- A single embedded collar of the entire actual exposed boundary in the original compact
plumbed space. Brown's construction applies because this precise subspace is compact. -/
theorem exposedFaces_collared : IsCollared (Subtype.val : exposedFaces → Plumbing) := by
  let : CompactSpace exposedFaces := isCompact_iff_compactSpace.mp isCompact_exposedFaces
  exact exposedFaces_locallyCollared.isCollared Subtype.val_injective

/-- In particular one original open neighborhood, including every branch seam, has the
product factor [0,1) with depth zero at the given boundary inclusion. -/
theorem exists_global_boundary_collar :
    ∃ c : exposedFaces × CollarDepth → Plumbing, IsOpenEmbedding c ∧
      (∀ p : exposedFaces, c (p, ⟨0, by norm_num⟩) = p.val) ∧
      ∀ p, c p ∈ exposedFaces ↔ p.2.val = 0 := by
  obtain ⟨c, h⟩ := exposedFaces_collared
  refine ⟨c, h.isOpenEmbedding, h.apply_zero, fun p => ?_⟩
  have he := Set.ext_iff.mp h.preimage_range p
  change (c p ∈ range (Subtype.val : exposedFaces → Plumbing)) ↔ _ at he
  rw [Subtype.range_coe] at he
  exact he.trans ⟨fun h => congrArg Subtype.val h.2, fun h => ⟨trivial, Subtype.ext h⟩⟩

end Smoothability.EightPlumbing
