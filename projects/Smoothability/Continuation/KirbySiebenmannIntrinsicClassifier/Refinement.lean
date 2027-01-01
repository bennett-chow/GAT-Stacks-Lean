import Continuation.KirbySiebenmannAtlasHomotopy.Refinement
import Continuation.KirbySiebenmannVertexIndependence.Canonical

/-! Actual vertex lifts and canonical cohomology maps commute with chart-cover refinement. -/
noncomputable section
open CategoryTheory Opposite Set TopologicalSpace
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {M : TopCat.{0}} {ι κ E : Type} [NormedAddCommGroup E]
  (W : κ → Opens M) (U : ι → Opens M) (r : κ → ι) (hr : ∀ i, W i ≤ U (r i))

/-- Each original subordinate simplex has the same base value and the same reindexed
vertex labels after the refinement as in the direct lift through those labels. -/
theorem vertexCechMap_comp_singularCechRefinement (V : M → Opens M) (l : M → κ)
    (hl : ∀ x p, p ∈ V x → (V x : Set M) ⊆ W (l p)) :
    vertexCechMap W V l hl ≫ singularCechRefinement W U r hr =
      vertexCechMap U V (r ∘ l) (fun x p hp => (hl x p hp).trans (hr (l p))) := by
  let hu (x p : M) (hp : p ∈ V x) : (V x : Set M) ⊆ U ((r ∘ l) p) :=
    (hl x p hp).trans (hr (l p))
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  apply ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).injective
  ext t
  apply cech_points_eq_of_components
  · refine (singularCechRefinement_base W U r hr n.unop _ t).trans ?_
    exact (vertexCechMap_ambient W V l hl n.unop σ t).trans
      (vertexCechMap_ambient U V (r ∘ l) hu n.unop σ t).symm
  · intro i
    refine (singularCechRefinement_index W U r hr n.unop _ i t).trans ?_
    exact (congrArg r (vertexOverlap_component W V l hl σ t i)).trans
      (vertexOverlap_component U V (r ∘ l) hu σ t i).symm

/-- Passing to an actual covering refinement leaves the canonical ordinary pullback unchanged. -/
theorem chartClassifierPullback_refinement [T2Space M] [CompactSpace M]
    (hW : ∀ x, ∃ i, x ∈ W i) (hU : ∀ x, ∃ i, x ∈ U i)
    (f : singularCechDiagonal U ⟶ topBar E) (d : ℕ) :
    chartClassifierPullback W hW (singularCechRefinement W U r hr ≫ f) d =
      chartClassifierPullback U hU f d := by
  obtain ⟨l, V, hV, hl⟩ := exists_vertex_cover_refinement W hW
  let hu (x p : M) (hp : p ∈ V x) : (V x : Set M) ⊆ U ((r ∘ l) p) :=
    (hl x p hp).trans (hr (l p))
  rw [chartClassifierPullback_eq W hW _ d V hV l hl,
    chartClassifierPullback_eq U hU f d V hV (r ∘ l) hu,
    ← Category.assoc, vertexCechMap_comp_singularCechRefinement]

end Smoothability
