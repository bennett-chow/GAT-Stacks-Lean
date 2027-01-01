import Continuation.KirbySiebenmannVertexIndependence.Canonical
import Continuation.KirbySiebenmannClassifyingPair.Inclusion

/-! Finite-axis stabilization of the transfer on the original singular cohomology. -/
noncomputable section
open CategoryTheory Set TopologicalSpace
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M : TopCat.{0}} {ι E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E']

private theorem vertexClassifierPullback_postcomp (V : M → Opens M) (hV : ∀ x, x ∈ V x)
    (f : vertexSmallSingularSet V ⟶ topBar E) (u : topBar E ⟶ topBar E') (d : ℕ) :
    vertexClassifierPullback V hV d (f ≫ u) =
      TopCat.singularCohomologyMap (SSet.toTop.map u) d ≫ vertexClassifierPullback V hV d f := by
  have hu : u ≫ sSetTopAdj.unit.app (topBar E') =
      sSetTopAdj.unit.app (topBar E) ≫ TopCat.toSSet.map (SSet.toTop.map u) :=
    sSetTopAdj.unit.naturality u
  unfold vertexClassifierPullback
  change simplexModTwoPullback ((f ≫ u) ≫ _) d ≫ _ =
    simplexModTwoPullback (TopCat.toSSet.map (SSet.toTop.map u)) d ≫ _
  rw [Category.assoc f, hu]
  simp only [simplexModTwoPullback_comp, Category.assoc]

theorem chartClassifierPullback_postcomp [T2Space M] [CompactSpace M] (U : ι → Opens M)
    (hU : ∀ x, ∃ i, x ∈ U i) (f : singularCechDiagonal U ⟶ topBar E)
    (u : topBar E ⟶ topBar E') (d : ℕ) :
    chartClassifierPullback U hU (f ≫ u) d =
      TopCat.singularCohomologyMap (SSet.toTop.map u) d ≫ chartClassifierPullback U hU f d := by
  obtain ⟨a, V, hV, ha⟩ := exists_vertex_cover_refinement U hU
  rw [chartClassifierPullback_eq U hU (f ≫ u) d V hV a ha,
    chartClassifierPullback_eq U hU f d V hV a ha, ← Category.assoc,
    vertexClassifierPullback_postcomp]

end Smoothability
