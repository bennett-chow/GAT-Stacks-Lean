import Continuation.KirbySiebenmannIntrinsicClassifier.Refinement
import Continuation.KirbySiebenmannIntrinsicClassifier.Homotopy
import Continuation.KirbySiebenmannAtlasHomotopy.Transport

/-! Ordinary transfer across covering atlases of isomorphic neighborhoods. -/
noncomputable section
open CategoryTheory TopologicalSpace
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {M : TopCat.{0}} [T2Space M] [CompactSpace M] {E X ι μ : Type}
  [TopologicalSpace X] [NormedAddCommGroup E] {s : C(M, X)} {π : C(X, M)}

/-- The canonical transfers of the two original classifying maps agree on ordinary singular
cohomology whenever the underlying whole-fiber neighborhoods are isomorphic over the base
and zero section. The covers can have unrelated indices and domains. -/
theorem chartClassifierPullback_eq_of_neighborhood_homeomorph
    (N T : Opens X) (H : N ≃ₜ T) (hπ : ∀ z, π (H z).val = π z.val)
    (hs : ∀ y (hy : s y ∈ N), (H ⟨s y, hy⟩).val = s y)
    (a : ι → TopologicalMicrobundleChart E s π) (b : μ → TopologicalMicrobundleChart E s π)
    (ha : ∀ i, (a i).FillsOverBase N) (hb : ∀ i, (b i).FillsOverBase T)
    (hA : ∀ x, ∃ i, x ∈ (a i).baseSet) (hB : ∀ x, ∃ i, x ∈ (b i).baseSet) (d : ℕ) :
    chartClassifierPullback (fun i => (a i).baseSet) hA (chartCechBarMap (B := M) N a ha) d =
      chartClassifierPullback (fun i => (b i).baseSet) hB (chartCechBarMap (B := M) T b hb) d := by
  let W (j : ι × μ) := (a j.1).baseSet ⊓ (b j.2).baseSet
  have hW (x : M) : ∃ j, x ∈ W j := by
    obtain ⟨i, hi⟩ := hA x
    obtain ⟨k, hk⟩ := hB x
    exact ⟨(i, k), hi, hk⟩
  have hr (j : ι × μ) : W j ≤ (a j.1).baseSet := inf_le_left
  have hq (j : ι × μ) : W j ≤ (b j.2).baseSet := inf_le_right
  obtain ⟨H'⟩ := nonempty_chartCechBarHomotopy_of_neighborhood_homeomorph W N T H hπ hs
    a b ha hb Prod.fst Prod.snd hr hq
  exact (chartClassifierPullback_refinement W _ Prod.fst hr hW hA _ d).symm.trans
    ((chartClassifierPullback_eq_of_homotopy W hW H' d).trans
      (chartClassifierPullback_refinement W _ Prod.snd hq hW hB _ d))

end Smoothability
