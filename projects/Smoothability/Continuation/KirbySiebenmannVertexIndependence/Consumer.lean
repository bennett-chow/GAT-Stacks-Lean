import Continuation.KirbySiebenmannVertexIndependence.All
import Continuation.KirbySiebenmannCechBar.Stabilization

/-! Transfer through the actual enlarged fiber for a stabilized filling atlas. -/
noncomputable section
open CategoryTheory TopologicalSpace
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {B : TopCat.{0}} [T2Space B] [CompactSpace B] {X E V ι : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedAddCommGroup V] {s : C(B, X)} {π : C(X, B)}

example (N : Opens X) (c : ι → TopologicalMicrobundleChart E s π) (hc : ∀ i, (c i).FillsOverBase N)
    (hU : ∀ x, ∃ i, x ∈ (c i).baseSet) (d : ℕ) :
    chartClassifierPullback (fun i => (c i).baseSet) hU
      (chartCechBarMap (fullStabilizedNeighborhood N V) (fun i => (c i).stabilize V)
        (fun i => fillsOverBase_stabilize N V (c i) (hc i))) d =
      TopCat.singularCohomologyMap (SSet.toTop.map (topBarStabilization E V)) d ≫
        chartClassifierPullback (fun i => (c i).baseSet) hU (chartCechBarMap N c hc) d := by
  rw [← chartCechBarMap_stabilization N V c hc]
  exact chartClassifierPullback_postcomp _ hU _ _ d

end Smoothability
