/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.UniformSpace.CompactFamilyBounds

/-! # Compact restricted preimages from actual boundary exclusion

Continuity on the compact closure and exclusion of the frontier give compactness
of the entire restricted preimage. A common parameter neighborhood preserves this
conclusion from joint continuity. No ambient separation axiom is required.
-/

open Set Topology

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed target whose preimage misses the frontier has a compact entire
preimage in the restricted domain when that domain has compact closure. -/
theorem IsCompact.preimage_restrict_of_disjoint_frontier {A : Set X}
    (hA : IsCompact (closure A)) {f : X → Y} (hf : ContinuousOn f (closure A))
    {S : Set Y} (hS : IsClosed S) (havoid : Disjoint (frontier A) (f ⁻¹' S)) :
    IsCompact ((fun x : A => f x) ⁻¹' S) := by
  let : CompactSpace (closure A) := isCompact_iff_compactSpace.mp hA
  have hfc : Continuous (fun x : closure A => f x) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hK : IsCompact ((fun x : closure A => f x) ⁻¹' S) :=
    (hS.preimage hfc).isCompact
  have hsub : closure A ∩ f ⁻¹' S ⊆ A := by
    intro x hx
    by_contra hn
    have hfront : x ∈ frontier A := ⟨hx.1, fun hi => hn (interior_subset hi)⟩
    exact disjoint_left.mp havoid hfront hx.2
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert hK.image continuous_subtype_val using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, subset_closure y.property⟩, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hsub ⟨y.property, hy⟩⟩, hy, rfl⟩

/-- Joint continuity preserves boundary exclusion on one open parameter
neighborhood and makes every entire restricted closed-target preimage compact. -/
theorem ContinuousOn.exists_open_compact_preimage_restrict
    {A : Set X} {f : P → X → Y}
    (hf : ContinuousOn (fun q : P × X => f q.1 q.2) (univ ×ˢ closure A))
    (hA : IsCompact (closure A)) {S : Set Y} (hS : IsClosed S)
    (p₀ : P) (hboundary : ∀ x ∈ frontier A, f p₀ x ∉ S) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      ∀ p ∈ U, IsCompact ((fun x : A => f p x) ⁻¹' S) := by
  have hfront : IsCompact (frontier A) :=
    hA.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier A) := isCompact_iff_compactSpace.mp hfront
  have hc : Continuous (fun q : P × frontier A => f q.1 q.2) :=
    hf.comp_continuous (continuous_id.prodMap continuous_subtype_val)
      (fun q => ⟨mem_univ _, frontier_subset_closure q.2.property⟩)
  obtain ⟨U, V, hU, _, hp, hV, hUV⟩ :=
    hc.continuousOn.exists_open_prod_mapsTo (H := fun p (x : frontier A) => f p x)
      isOpen_univ isCompact_univ (fun _ _ => mem_univ _) hS.isOpen_compl
      (fun x _ => hboundary x x.property)
  refine ⟨U, hU, hp, fun p hp => ?_⟩
  apply hA.preimage_restrict_of_disjoint_frontier
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨mem_univ _, hx⟩)) hS
  apply disjoint_left.mpr
  intro x hx hxs
  exact (hUV p hp ⟨x, hx⟩ (hV (mem_univ _))).2 hxs
