import Continuation.KirbySiebenmannAtlasHomotopy.Transport
import Continuation.KirbySiebenmannChoiceIndependence.Isomorphism

/-! Independence of the original diagonal classifying map under neighborhood and atlas choice.
-/
noncomputable section
open CategoryTheory Set TopologicalSpace IndexTheory.Donaldson
open scoped Simplicial
namespace Smoothability
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]

/-- Any two actual whole-fiber diagonal bundle neighborhoods give simplicially homotopic
classifying maps on a common refinement of their prescribed atlases. -/
theorem nonempty_diagonal_chartCechBarHomotopy {κ ι μ : Type} (W : κ → Opens M)
    (N T : Opens (M × M)) (hN : IsDiagonalBundleNeighborhoodOn N ⊤)
    (hT : IsDiagonalBundleNeighborhoodOn T ⊤)
    (a : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)))
    (b : μ → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)))
    (ha : ∀ i, (a i).FillsOverBase N) (hb : ∀ i, (b i).FillsOverBase T)
    (r : κ → ι) (q : κ → μ) (hr : ∀ i, W i ≤ (a (r i)).baseSet)
    (hq : ∀ i, W i ≤ (b (q i)).baseSet) :
    Nonempty (SSet.Homotopy (refinedChartCechBarMap (B := TopCat.of M) W N a ha r hr)
      (refinedChartCechBarMap (B := TopCat.of M) W T b hb q hq)) := by
  obtain ⟨H, hp, _, hs⟩ := exists_diagonal_bundle_neighborhood_isomorphism N T hN hT
  have hzero (y : M) (hy : (y, y) ∈ N) : (H ⟨(y, y), hy⟩).val = (y, y) := by
    obtain ⟨c, hyc, _, hfill⟩ := hT.2 y trivial
    have he : c.chart.source = (T : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) := hfill
    have hm : (y, y) ∈ (T : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) :=
      he ▸ c.section_mem_source y hyc
    exact congrArg Subtype.val (hs y hy hm.1)
  exact nonempty_chartCechBarHomotopy_of_neighborhood_homeomorph (B := TopCat.of M)
    W N T H hp hzero a b ha hb r q hr hq

end Smoothability
