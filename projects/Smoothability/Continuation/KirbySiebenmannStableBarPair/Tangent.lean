import Continuation.KirbySiebenmannStableBarPair.Restriction
import Continuation.KirbySiebenmannIntrinsicClassifier.Tangent
import Continuation.KirbySiebenmannVertexIndependence.Naturality
import Continuation.KirbySiebenmannCechBar.Stabilization

/-! Stable cohomology classes pull back to the original topological tangent four-bundle. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily IndexTheory.Donaldson
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace Model4 M]

def stableTangentClassifierPullback (d : ℕ) :
    (SSet.toTop.obj (stableTopBar Model4)).singularCohomology R₂ k R₂ d ⟶
      (TopCat.of M).singularCohomology R₂ k R₂ d :=
  stableBarRestriction Model4 0 d ≫ tangentClassifierPullback M d

def axisChartPullback {B : TopCat.{0}} [T2Space B] [CompactSpace B] {X E ι : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] {s : C(B, X)} {π : C(X, B)} (N : Opens X)
    (c : ι → TopologicalMicrobundleChart E s π) (hc : ∀ i, (c i).FillsOverBase N)
    (hU : ∀ x, ∃ i, x ∈ (c i).baseSet) (d : ℕ) :=
  chartClassifierPullback (M := B) (fun i => (c i).baseSet) hU
    (chartCechBarMap (B := B) (fullStabilizedNeighborhood N ℝ) (fun i => (c i).stabilize ℝ)
      (fun i => fillsOverBase_stabilize N ℝ (c i) (hc i))) d

private theorem axisChartPullback_eq {B : TopCat.{0}} [T2Space B] [CompactSpace B] {X E ι : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] {s : C(B, X)} {π : C(X, B)} (N : Opens X)
    (c : ι → TopologicalMicrobundleChart E s π) (hc : ∀ i, (c i).FillsOverBase N)
    (hU : ∀ x, ∃ i, x ∈ (c i).baseSet) (d : ℕ) :
    axisChartPullback N c hc hU d = TopCat.singularCohomologyMap
      (SSet.toTop.map (topBarStabilization E ℝ)) d ≫
        chartClassifierPullback (M := B) _ hU (chartCechBarMap (B := B) N c hc) d := by
  unfold axisChartPullback
  rw [← chartCechBarMap_stabilization N ℝ c hc]
  exact chartClassifierPullback_postcomp _ hU _ _ d

/-- The stable pullback agrees with computation after the first fixed-axis stabilization
of the actual filling atlas. -/
theorem stableTangentClassifierPullback_first_axis (d : ℕ) (N : Opens (M × M)) {ι : Type}
    (c : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (hc : ∀ i, (c i).FillsOverBase N)
    (hU : ∀ x, ∃ i, x ∈ (c i).baseSet) :
    stableTangentClassifierPullback M d = stableBarRestriction Model4 1 d ≫
      axisChartPullback (B := TopCat.of M) (E := Model4) N c hc hU d := by
  let f := chartCechBarMap (B := TopCat.of M) (E := Model4)
    (s := topologicalDiagonalSection (M := M)) (π := topologicalDiagonalProjection (M := M)) N c hc
  let C := chartClassifierPullback (M := TopCat.of M) (E := Model4) _ hU f d
  have h := axisChartPullback_eq (B := TopCat.of M) (E := Model4) N c hc hU d
  have hc' := tangentClassifierPullback_eq M d N c hc hU
  exact (congrArg (stableBarRestriction Model4 0 d ≫ ·) hc').trans
    ((congrArg (· ≫ C) (stableBarRestriction_succ Model4 0 d).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (stableBarRestriction Model4 1 d ≫ ·) h.symm)))

end Smoothability
