/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Compactness.Compact

/-! # Finite observation covers of original compact subsets -/
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus.Compactness

/-- A relative neighborhood cover restricts to a finite cover on each compact
subset, even when the covering sets are closed observation images. -/
theorem exists_finite_cover_of_relative_neighborhoods
    {X ι : Type*} [TopologicalSpace X] {S Q : Set X} (B : ι → Set X)
    (hB : ∀ x ∈ S, ∃ i, B i ∈ 𝓝[S] x) (hQ : IsCompact Q) (hQS : Q ⊆ S) :
    ∃ F : Finset ι, Q ⊆ ⋃ i ∈ F, B i := by
  classical
  choose j hj using fun x : Q => hB x.val (hQS x.property)
  obtain ⟨F, hF⟩ := hQ.elim_nhdsWithin_subcover'
    (fun x hx => B (j ⟨x, hx⟩)) (fun x hx => (nhdsWithin_mono x hQS) (hj ⟨x, hx⟩))
  refine ⟨F.image j, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hF hx)
  exact mem_iUnion₂.mpr ⟨j y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hxy⟩

end RicciFlow.Analysis.Calculus.Compactness
