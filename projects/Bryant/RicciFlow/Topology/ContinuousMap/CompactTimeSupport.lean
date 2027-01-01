/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Compactness.Compact

/-! # A common spatial support on a compact parameter set -/
set_option autoImplicit false
open Filter Set
open scoped Topology
namespace RicciFlow.Topology
variable {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [Zero Y]

/-- Locally uniform compact spatial support becomes one compact spatial support
on a compact parameter set. Neither continuity of the family nor a metric is
needed for this finite-cover argument. -/
theorem exists_common_compact_support_of_locally_uniform {S : Set T} (hS : IsCompact S)
    {h : T → X → Y}
    (hs : ∀ t ∈ S, ∃ U ∈ 𝓝[S] t, ∃ K : Set X, IsCompact K ∧
      ∀ s ∈ U, ∀ x ∉ K, h s x = 0) :
    ∃ K : Set X, IsCompact K ∧ ∀ s ∈ S, ∀ x ∉ K, h s x = 0 := by
  classical
  have hloc (t : S) : ∃ U : Set T, IsOpen U ∧ (t : T) ∈ U ∧
      ∃ K : Set X, IsCompact K ∧ ∀ s ∈ U ∩ S, ∀ x ∉ K, h s x = 0 := by
    obtain ⟨V, hV, K, hK, hz⟩ := hs t t.2
    obtain ⟨U, hU, htU, hUV⟩ := mem_nhdsWithin.1 hV
    exact ⟨U, hU, htU, K, hK, fun s hs x hx => hz s (hUV hs) x hx⟩
  choose U hU htU K hK hz using hloc
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover U hU
    (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, htU ⟨t, ht⟩⟩)
  refine ⟨⋃ t ∈ F, K t, F.isCompact_biUnion (fun t _ => hK t), ?_⟩
  intro s hs x hx
  obtain ⟨t, ht, hst⟩ := mem_iUnion₂.mp (hF hs)
  exact hz t s ⟨hst, hs⟩ x (fun hxK => hx (mem_iUnion₂.mpr ⟨t, ht, hxK⟩))

end RicciFlow.Topology
