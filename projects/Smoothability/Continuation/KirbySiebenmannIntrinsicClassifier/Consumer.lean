import Continuation.KirbySiebenmannIntrinsicClassifier.All

/-! Two independently supplied reading maps induce the same ordinary degree-four class. -/
noncomputable section
open CategoryTheory TopologicalSpace Smoothability IndexTheory.Donaldson
open Smoothability.TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

example {M ι μ : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (N T : Opens (M × M))
    (a : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)))
    (b : μ → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)))
    (ha : ∀ i, (a i).FillsOverBase N) (hb : ∀ i, (b i).FillsOverBase T)
    (hA : ∀ x, ∃ i, x ∈ (a i).baseSet) (hB : ∀ x, ∃ i, x ∈ (b i).baseSet)
    (f : singularCechDiagonal (B := TopCat.of M) (fun i => (a i).baseSet) ⟶ topBar Model4)
    (g : singularCechDiagonal (B := TopCat.of M) (fun i => (b i).baseSet) ⟶ topBar Model4)
    (hf : ReadsWholeFiberTransitions (B := TopCat.of M) a f)
    (hg : ReadsWholeFiberTransitions (B := TopCat.of M) b g)
    (β : (SSet.toTop.obj (topBar Model4)).singularCohomology R₂ F₂ R₂ 4) :
    chartClassifierPullback (M := TopCat.of M) (E := Model4) (fun i => (a i).baseSet) hA f 4 β =
      chartClassifierPullback (M := TopCat.of M) (E := Model4)
        (fun i => (b i).baseSet) hB g 4 β := by
  have h₁ := hf.unique (chartCechBarMap_reads (B := TopCat.of M) N a ha)
  have h₂ := hg.unique (chartCechBarMap_reads (B := TopCat.of M) T b hb)
  rw [h₁, h₂, ← tangentClassifierPullback_eq M 4 N a ha hA,
    ← tangentClassifierPullback_eq M 4 T b hb hB]
