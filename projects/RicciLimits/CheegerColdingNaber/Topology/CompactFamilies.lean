/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Finite compact families in a common chart

These general foundations support the CFSZ compact-core transport and curvature-energy
arguments. No differential-geometric conclusion is asserted here.
-/

open Set Topology

namespace Topology

/-- A finite family of compact embedded spaces can be transported through a single member
of a directed open cover. The conclusion records the actual composite maps. -/
theorem exists_disjoint_embeddings_of_directed_cover
    {ι κ X Y : Type*} {A : ι → Type*} [Finite ι] [Nonempty κ]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [TopologicalSpace X] [TopologicalSpace Y]
    (U : κ → Set X) (hopen : ∀ k, IsOpen (U k))
    (hcover : (⋃ k, U k) = univ) (hdirected : Directed (· ⊆ ·) U)
    (φ : ∀ k, U k → Y) (hφ : ∀ k, IsEmbedding (φ k))
    (ψ : ∀ i, A i → X) (hψ : ∀ i, IsEmbedding (ψ i))
    (hdisjoint : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))) :
    ∃ k, ∃ hmem : ∀ i a, ψ i a ∈ U k,
      (∀ i, IsEmbedding (φ k ∘ codRestrict (ψ i) (U k) (hmem i))) ∧
      Pairwise fun i j =>
        Disjoint (range (φ k ∘ codRestrict (ψ i) (U k) (hmem i)))
          (range (φ k ∘ codRestrict (ψ j) (U k) (hmem j))) := by
  have hcompact : IsCompact (⋃ i, range (ψ i)) :=
    isCompact_iUnion fun i => isCompact_range (hψ i).continuous
  obtain ⟨k, hk⟩ := hcompact.elim_directed_cover U hopen
    (by rw [hcover]; exact subset_univ _) hdirected
  let hmem : ∀ i a, ψ i a ∈ U k :=
    fun i a => hk (mem_iUnion.mpr ⟨i, mem_range_self a⟩)
  refine ⟨k, hmem, fun i => (hφ k).comp ((hψ i).codRestrict (U k) (hmem i)), ?_⟩
  intro i j hij
  rw [disjoint_range_iff]
  intro a b hab
  have heq : ψ i a = ψ j b := congrArg Subtype.val ((hφ k).injective hab)
  exact (disjoint_range_iff.mp (hdisjoint hij) a b) heq

end Topology
