import Continuation.KirbySiebenmannIntrinsicClassifier.Neighborhood
import Continuation.KirbySiebenmannAtlasHomotopy.Diagonal

/-! An intrinsic ordinary cohomology pullback of the original topological tangent four-bundle. -/
noncomputable section
open CategoryTheory Set TopologicalSpace IndexTheory.Donaldson
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]

/-- A single ordinary cohomology morphism is computed by every admissible original diagonal
neighborhood and every covering whole-fiber atlas on it. -/
theorem existsUnique_tangentClassifierPullback (d : ℕ) :
    ∃! P : (SSet.toTop.obj (topBar Model4)).singularCohomology R₂ F₂ R₂ d ⟶
      (TopCat.of M).singularCohomology R₂ F₂ R₂ d,
      ∀ (N : Opens (M × M)) (ι : Type)
        (a : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
          (topologicalDiagonalProjection (M := M))) (ha : ∀ i, (a i).FillsOverBase N)
        (hA : ∀ x, ∃ i, x ∈ (a i).baseSet),
        P = chartClassifierPullback (M := TopCat.of M) (E := Model4)
          (fun i => (a i).baseSet) hA
          (chartCechBarMap (B := TopCat.of M) (E := Model4)
            (s := topologicalDiagonalSection (M := M))
            (π := topologicalDiagonalProjection (M := M)) N a ha) d := by
  obtain ⟨T, _, h⟩ := exists_diagonal_full_fiber_bundle_neighborhood (M := M)
  have hT := (isDiagonalBundleNeighborhoodOn_top_iff T).mpr h
  choose b hmem hf using h
  have hb (i : M) : (b i).FillsOverBase T := hf i
  have hB (x : M) : ∃ i, x ∈ (b i).baseSet := ⟨x, hmem x⟩
  let P := chartClassifierPullback (M := TopCat.of M) (E := Model4)
    (fun i => (b i).baseSet) hB (chartCechBarMap (B := TopCat.of M) (E := Model4)
      (s := topologicalDiagonalSection (M := M))
      (π := topologicalDiagonalProjection (M := M)) T b hb) d
  refine ⟨P, ?_, fun Q hQ => hQ T M b hb hB⟩
  intro N ι a ha hA
  have hN : IsDiagonalBundleNeighborhoodOn N ⊤ :=
    (isDiagonalBundleNeighborhoodOn_top_iff N).mpr fun y => by
      obtain ⟨i, hi⟩ := hA y
      exact ⟨a i, hi, ha i⟩
  obtain ⟨H, hp, _, hs⟩ := exists_diagonal_bundle_neighborhood_isomorphism T N hT hN
  have hzero (y : M) (hy : (y, y) ∈ T) : (H ⟨(y, y), hy⟩).val = (y, y) := by
    obtain ⟨c, hyc, _, hfill⟩ := hN.2 y trivial
    have he : c.chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) := hfill
    have hm : (y, y) ∈ (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) :=
      he ▸ c.section_mem_source y hyc
    exact congrArg Subtype.val (hs y hy hm.1)
  exact chartClassifierPullback_eq_of_neighborhood_homeomorph (M := TopCat.of M)
    T N H hp hzero b a hb ha hB hA d

/-- Pull ordinary mod-two cohomology of the actual realized TOP four-bar back to the manifold
by its topological tangent microbundle. -/
def tangentClassifierPullback (d : ℕ) :
    (SSet.toTop.obj (topBar Model4)).singularCohomology R₂ F₂ R₂ d ⟶
      (TopCat.of M).singularCohomology R₂ F₂ R₂ d :=
  (existsUnique_tangentClassifierPullback M d).exists.choose

theorem tangentClassifierPullback_eq (d : ℕ) (N : Opens (M × M))
    {ι : Type}
    (a : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (ha : ∀ i, (a i).FillsOverBase N)
    (hA : ∀ x, ∃ i, x ∈ (a i).baseSet) :
    tangentClassifierPullback M d = chartClassifierPullback (M := TopCat.of M) (E := Model4)
      (fun i => (a i).baseSet) hA (chartCechBarMap (B := TopCat.of M) (E := Model4)
        (s := topologicalDiagonalSection (M := M))
        (π := topologicalDiagonalProjection (M := M)) N a ha) d :=
  (existsUnique_tangentClassifierPullback M d).exists.choose_spec N ι a ha hA

end Smoothability
