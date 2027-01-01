import Continuation.KirbySiebenmannFiniteLinearPL.Signs
import Continuation.KirbySiebenmannIntrinsicClassifier.Tangent
import Continuation.KirbySiebenmannStableBarPair.Restriction

/-! Ordinary vanishing for classes restricting trivially to PL on a genuine reduced atlas. -/
noncomputable section
open CategoryTheory Set TopologicalSpace IndexTheory.Donaldson
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- A real factorization of a chart classifier through the PL bar kills every ordinary
class whose restriction along the same realized PL inclusion is zero. -/
theorem chartClassifierPullback_zero_of_pl_lift {M : TopCat.{0}} [T2Space M] [CompactSpace M]
    {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : ι → Opens M)
    (hU : ∀ x, ∃ i, x ∈ U i) (f : singularCechDiagonal U ⟶ topBar E)
    (g : singularCechDiagonal U ⟶ plBar E) (hg : g ≫ plBarInclusion E = f)
    (d : ℕ) (b : (SSet.toTop.obj (topBar E)).singularCohomology R₂ F₂ R₂ d)
    (hb : TopCat.singularCohomologyMap (SSet.toTop.map (plBarInclusion E)) d b = 0) :
    chartClassifierPullback U hU f d b = 0 := by
  obtain ⟨a, V, hV, ha⟩ := exists_vertex_cover_refinement U hU
  rw [chartClassifierPullback_eq U hU f d V hV a ha, ← hg]
  let l := vertexCechMap U V a ha
  let I := plBarInclusion E
  have hn : I ≫ sSetTopAdj.unit.app (topBar E) =
      sSetTopAdj.unit.app (plBar E) ≫ TopCat.toSSet.map (SSet.toTop.map I) :=
    sSetTopAdj.unit.naturality I
  have hz : simplexModTwoPullback (TopCat.toSSet.map (SSet.toTop.map I)) d b = 0 := hb
  change (simplexModTwoPullback ((l ≫ g ≫ I) ≫ sSetTopAdj.unit.app (topBar E)) d ≫
    (vertexSmallRestrictionIso V hV d).inv) b = 0
  rw [Category.assoc, Category.assoc, hn]
  simp only [simplexModTwoPullback_comp, ConcreteCategory.comp_apply, hz, map_zero]

/-- For a full diagonal tangent atlas whose changes preserve the signed generators of
an ordered four-frame, every stable relative degree-four class has zero intrinsic
ordinary tangent pullback. The signs may change between components of an overlap. -/
theorem tangentClassifierPullback_stable_relative_zero_of_basis_signs
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    {ι : Type} (basis : Module.Basis (Fin 4) ℝ Model4) (N : Opens (M × M))
    (a : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (ha : ∀ i, (a i).FillsOverBase N)
    (hA : ∀ x, ∃ i, x ∈ (a i).baseSet)
    (hs : ∀ i j (y : M), y ∈ (a i).baseSet → y ∈ (a j).baseSet →
      ∃ L : Model4 ≃L[ℝ] Model4,
        (∀ v : Model4, ((a j).chart ((a i).chart.symm (y, v))).2 = L v) ∧
        ∀ k, L (basis k) = basis k ∨ L (basis k) = -basis k)
    (b : (SSet.toTop.obj (stableTopBar Model4)).singularCohomology R₂ F₂ R₂ 4)
    (hb : ∃ v : (stableCylinderPair Model4).singularCohomology R₂ F₂ R₂ 4,
      (stableCylinderPair Model4).singularCohomologyπ R₂ F₂ R₂ 4 v =
        TopCat.singularCohomologyMap (stableCylinderProjection Model4) 4 b) :
    tangentClassifierPullback M 4 (stableBarRestriction Model4 0 4 b) = 0 := by
  obtain ⟨g, hg, _⟩ := existsUnique_chartCechBarMap_pl_lift_of_basis_signs (B := TopCat.of M)
    basis N a ha hs
  rw [tangentClassifierPullback_eq M 4 N a ha hA]
  exact chartClassifierPullback_zero_of_pl_lift (M := TopCat.of M) _ hA _ g hg 4 _
    ((relative_lift_iff_restriction_zero _ _).mp (stable_relative_lift_stage Model4 0 b hb))

end Smoothability
