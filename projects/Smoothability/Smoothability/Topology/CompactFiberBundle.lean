/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.ShrinkingLemma

/-! # Compact fibres over compact subsets of a bundle base -/

public section
noncomputable section
open Bundle Set Topology

namespace Smoothability
variable {B F : Type*} {E : B → Type*}
  [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [CompactSpace F]

/-- Above a compact subset of one trivializing neighbourhood, a compact-fibre bundle is compact. -/
theorem isCompact_bundle_preimage_of_subset_baseSet
    (e : Trivialization F (π F E)) {K : Set B} (hK : IsCompact K) (hKe : K ⊆ e.baseSet) :
    IsCompact ((π F E) ⁻¹' K) := by
  have hs : K ×ˢ (univ : Set F) ⊆ e.target := by
    simpa only [e.target_eq] using prod_mono_left hKe
  have hc := (hK.prod isCompact_univ).image_of_continuousOn
    (e.toOpenPartialHomeomorph.continuousOn_symm.mono hs)
  have he : e.toOpenPartialHomeomorph.symm '' (K ×ˢ (univ : Set F)) =
      (π F E) ⁻¹' K := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqt : q ∈ e.target := hs hq
      simpa only [mem_preimage, e.proj_symm_apply hqt] using hq.1
    · intro hp
      have hps : p ∈ e.source := by
        rw [e.source_eq]
        exact hKe hp
      refine ⟨e p, ?_, e.toOpenPartialHomeomorph.left_inv hps⟩
      exact ⟨(e.coe_fst hps).symm ▸ hp, mem_univ _⟩
  rwa [he] at hc

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

/-- A bundle with compact fibre over a Hausdorff base has compact preimages of compact sets. -/
theorem isCompact_bundle_preimage [T2Space B] {K : Set B} (hK : IsCompact K) :
    IsCompact ((π F E) ⁻¹' K) := by
  let U := fun x => (trivializationAt F E x).baseSet
  have hU : ∀ x, IsOpen (U x) := fun x => (trivializationAt F E x).open_baseSet
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU (fun x _ =>
    mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F E x⟩)
  obtain ⟨K', hK', hsub, heq⟩ := hK.finite_compact_cover t U (fun x _ => hU x) ht
  rw [heq, preimage_iUnion₂]
  exact t.isCompact_biUnion fun x _ =>
    isCompact_bundle_preimage_of_subset_baseSet (trivializationAt F E x) (hK' x) (hsub x)

/-- A fibre bundle with compact base and compact fibre has compact total space. -/
theorem compactSpace_bundle_totalSpace [T2Space B] [CompactSpace B] :
    CompactSpace (TotalSpace F E) := by
  apply isCompact_univ_iff.mp
  simpa only [preimage_univ] using
    (isCompact_bundle_preimage (F := F) (E := E) (isCompact_univ : IsCompact (univ : Set B)))

end Smoothability
