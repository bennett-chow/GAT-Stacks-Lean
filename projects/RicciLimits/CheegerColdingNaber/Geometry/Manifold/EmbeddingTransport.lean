/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import DifferentialGeometry.Topology.Embedding.LocalDiffeomorph

/-!
# Transport of smooth embedded submanifolds through partial diffeomorphisms

These statements preserve the actual composite map, its topological embedding,
smoothness and injectivity of its differential. The source model may have corners.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  {M N C : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace C] [ChartedSpace H'' C]

/-- Postcomposition inside the source of a partial diffeomorphism preserves embeddings. -/
theorem PartialDiffeomorph.comp_embedding (Φ : PartialDiffeomorph I J M N ∞)
    (f : C → M) (hf : IsEmbedding f) (hfs : ∀ x, f x ∈ Φ.source) :
    IsEmbedding (Φ ∘ f) := by
  exact Φ.toOpenPartialHomeomorph.isEmbedding_restrict.comp (hf.codRestrict Φ.source hfs)

/-- Postcomposition inside the source of a partial diffeomorphism preserves the
canonical smooth-embedding predicate, including for source models with corners. -/
theorem PartialDiffeomorph.comp_isSmoothEmbedding
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
    (Φ : PartialDiffeomorph I I M N' ∞) (f : C → M)
    (hf : IsSmoothEmbedding K I ∞ f) (hfs : ∀ x, f x ∈ Φ.source) :
    IsSmoothEmbedding K I ∞ (Φ ∘ f) := by
  refine ⟨hf.isImmersion.isLocalDiffeomorphOn_comp ?_, Φ.comp_embedding f hf.isEmbedding hfs⟩
  rintro ⟨y, x, rfl⟩
  exact Φ.isLocalDiffeomorphAt I I ∞ (hfs x)
