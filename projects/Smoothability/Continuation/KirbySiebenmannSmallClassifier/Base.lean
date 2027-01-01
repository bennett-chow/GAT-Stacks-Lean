import Continuation.KirbySiebenmannSmallClassifier.Transfer
import Continuation.KirbySiebenmannCechBar.Tangent

/-! The actual compact topological tangent atlas pulls bar classes back to ordinary singular H⁴. -/
noncomputable section
open CategoryTheory TopologicalSpace IndexTheory.Donaldson
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M : TopCat.{0}} {ι E : Type} [NormedAddCommGroup E]

/-- The composite on the original small singular simplices has a unique extension on
cohomology because the restriction map is a genuine isomorphism. -/
theorem existsUnique_vertexClassifierPullback (V : M → Opens M) (hV : ∀ x, x ∈ V x)
    (f : vertexSmallSingularSet V ⟶ topBar E) (d : ℕ) :
    ∃! P : (SSet.toTop.obj (topBar E)).singularCohomology R₂ F₂ R₂ d ⟶
      M.singularCohomology R₂ F₂ R₂ d,
      P ≫ simplexModTwoPullback (M.smallSingularSubcomplex (fun x => (V x : Set M))).ι d =
        simplexModTwoPullback (f ≫ sSetTopAdj.unit.app (topBar E)) d := by
  refine ⟨vertexClassifierPullback V hV d f, vertexClassifierPullback_restrict V hV d f, ?_⟩
  intro P hP
  apply (cancel_mono (vertexSmallRestrictionIso V hV d).hom).mp
  rw [vertexSmallRestrictionIso_hom, hP, vertexClassifierPullback_restrict]

/-- The datum keeps the covering atlas map and its original ambient cohomology target. -/
def HasVertexTransfer (U : ι → Opens M) (f : singularCechDiagonal U ⟶ topBar E) : Prop :=
  ∃ (a : M → ι) (V : M → Opens M), (∀ x, x ∈ V x) ∧
    ∃ ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p),
    ∃! P : (SSet.toTop.obj (topBar E)).singularCohomology R₂ F₂ R₂ 4 ⟶
      M.singularCohomology R₂ F₂ R₂ 4,
      P ≫ simplexModTwoPullback (M.smallSingularSubcomplex (fun x => (V x : Set M))).ι 4 =
        simplexModTwoPullback ((vertexCechMap U V a ha ≫ f) ≫ sSetTopAdj.unit.app (topBar E)) 4

theorem hasVertexTransfer_of_cover [T2Space M] [CompactSpace M] (U : ι → Opens M)
    (hU : ∀ x, ∃ i, x ∈ U i) (f : singularCechDiagonal U ⟶ topBar E) : HasVertexTransfer U f := by
  obtain ⟨a, V, hV, ha⟩ := exists_vertex_cover_refinement U hU
  exact ⟨a, V, hV, ha, existsUnique_vertexClassifierPullback V hV (vertexCechMap U V a ha ≫ f) 4⟩

/-- Every compact Hausdorff TOP four-manifold has actual diagonal transition data
giving a pullback on the original degree-four singular cohomology. -/
theorem exists_tangent_chartCechBarMap_transfer (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace Model4 X] :
    ∃ N : Opens (X × X), (∀ y : X, (y, y) ∈ N) ∧
    ∃ c : X → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := X))
        (topologicalDiagonalProjection (M := X)),
      (∀ i, i ∈ (c i).baseSet) ∧ (∀ i, (c i).FillsOverBase N) ∧
      ∃ f : singularCechDiagonal (B := TopCat.of X) (fun i => (c i).baseSet) ⟶ topBar Model4,
        ReadsWholeFiberTransitions (B := TopCat.of X) c f ∧ HasVertexTransfer (M := TopCat.of X)
          (fun i => (c i).baseSet) f := by
  obtain ⟨N, hN, c, hc, hfill, f, hf⟩ := exists_tangent_chartCechBarMap X
  exact ⟨N, hN, c, hc, hfill, f, hf, hasVertexTransfer_of_cover (M := TopCat.of X) _
    (fun x => ⟨x, hc x⟩) f⟩

end Smoothability
