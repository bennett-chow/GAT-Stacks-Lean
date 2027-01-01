import Continuation.KirbySiebenmannVertexIndependence.Canonical

/-! Homotopy invariance of the canonical pullback into ordinary mod-two singular cohomology. -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace Smoothability
open TopologicalHomeomorphismFamily

theorem chartClassifierPullback_eq_of_homotopy {M : TopCat.{0}} [T2Space M] [CompactSpace M]
    {ι E : Type} [NormedAddCommGroup E] (U : ι → Opens M) (hU : ∀ x, ∃ i, x ∈ U i)
    {f g : singularCechDiagonal U ⟶ topBar E} (H : SSet.Homotopy f g) (d : ℕ) :
    chartClassifierPullback U hU f d = chartClassifierPullback U hU g d := by
  obtain ⟨a, V, hV, ha⟩ := exists_vertex_cover_refinement U hU
  rw [chartClassifierPullback_eq U hU f d V hV a ha, chartClassifierPullback_eq U hU g d V hV a ha]
  have h := simplexModTwoPullback_eq_of_homotopy H d
  unfold vertexClassifierPullback
  simp only [Category.assoc, simplexModTwoPullback_comp, h]

end Smoothability
