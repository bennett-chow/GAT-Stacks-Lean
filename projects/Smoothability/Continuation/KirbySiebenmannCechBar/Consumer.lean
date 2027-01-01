import Continuation.KirbySiebenmannCechBar.All

/-! Genuine cover data determine the complete simplicial transition map uniquely. -/
noncomputable section
open CategoryTheory TopologicalSpace IndexTheory.Donaldson
open Smoothability Smoothability.TopologicalHomeomorphismFamily
example (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] :
    ∃ N : Opens (M × M), (∀ y : M, (y, y) ∈ N) ∧
    ∃ c : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)),
      (∀ i, i ∈ (c i).baseSet) ∧ (∀ i, (c i).FillsOverBase N) ∧
      ∃! f : singularCechDiagonal (B := TopCat.of M) (fun i => (c i).baseSet) ⟶ topBar Model4,
        ReadsWholeFiberTransitions (B := TopCat.of M) c f := by
  obtain ⟨N, hN, c, hcover, hfill, f, hf⟩ := exists_tangent_chartCechBarMap M
  exact ⟨N, hN, c, hcover, hfill, f, hf, fun _ hg => hg.unique hf⟩
