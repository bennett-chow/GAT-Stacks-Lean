import Continuation.KirbySiebenmannAtlasHomotopy.All

/-! Compare arbitrary admissible diagonal neighborhoods on their actual intersected chart cover. -/
noncomputable section
open CategoryTheory Set TopologicalSpace Smoothability IndexTheory.Donaldson
open scoped Simplicial
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
private abbrev Chart (M : Type) [TopologicalSpace M] :=
  TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
    (topologicalDiagonalProjection (M := M))

example (N T : Opens (M × M)) (hN : IsDiagonalBundleNeighborhoodOn N ⊤)
    (hT : IsDiagonalBundleNeighborhoodOn T ⊤) :
    ∃ (a b : M → Chart M) (ha : ∀ p, (a p).FillsOverBase N) (hb : ∀ p, (b p).FillsOverBase T),
      let W : M → Opens M := fun p => (a p).baseSet ⊓ (b p).baseSet
      (∀ p, p ∈ W p) ∧ Nonempty (SSet.Homotopy
        (refinedChartCechBarMap (B := TopCat.of M) W N a ha id (fun _ => inf_le_left))
        (refinedChartCechBarMap (B := TopCat.of M) W T b hb id (fun _ => inf_le_right))) := by
  choose a hmem hfill using (isDiagonalBundleNeighborhoodOn_top_iff N).mp hN
  choose b hmem' hfill' using (isDiagonalBundleNeighborhoodOn_top_iff T).mp hT
  refine ⟨a, b, hfill, hfill', fun p => ⟨hmem p, hmem' p⟩, ?_⟩
  exact nonempty_diagonal_chartCechBarHomotopy _ N T hN hT a b hfill hfill' id id
    (fun _ => inf_le_left) (fun _ => inf_le_right)
