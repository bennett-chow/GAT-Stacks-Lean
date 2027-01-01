import Continuation.KirbySiebenmannLinearBar.All
import Continuation.KirbySiebenmannCechBar.Tangent

/-! The projected linear lift reads actual coordinate changes on the original tangent atlas. -/
noncomputable section
open CategoryTheory Manifold Set Topology TopologicalSpace Smoothability
open Smoothability.TopologicalHomeomorphismFamily IndexTheory.Donaldson
open scoped Manifold ContDiff

example {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    [IsManifold 𝓘(ℝ, Model4) ∞ M] :
    ∃ N : Opens (M × M), (∀ y : M, (y, y) ∈ N) ∧
      ∃ a : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)), (∀ i, i ∈ (a i).baseSet) ∧
        ∃ hf : ∀ i, (a i).FillsOverBase N,
          ∃ g : singularCechDiagonal (B := TopCat.of M) (fun p => (a p).baseSet) ⟶
            fiberLinearBar Model4,
            g ≫ fiberLinearBarInclusion Model4 = chartCechBarMap (B := TopCat.of M) N a hf ∧
            ReadsWholeFiberTransitions (B := TopCat.of M) a
              (g ≫ fiberLinearBarInclusion Model4) := by
  obtain ⟨N, hdiag, hA⟩ := exists_diagonal_full_fiber_bundle_neighborhood (M := M)
  have hN := (isDiagonalBundleNeighborhoodOn_top_iff N).mpr hA
  obtain ⟨a, hbase, _, hf, g, hg, _⟩ :=
    exists_tangent_chartCechBarMap_fiberLinear_factorization N hN
  refine ⟨N, hdiag, a, hbase, hf, g, hg, ?_⟩
  rw [hg]
  exact chartCechBarMap_reads (B := TopCat.of M) N a hf
