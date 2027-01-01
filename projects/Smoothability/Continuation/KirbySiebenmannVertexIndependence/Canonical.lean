import Continuation.KirbySiebenmannVertexIndependence.Refinement
import Continuation.KirbySiebenmannSmallClassifier.Base

/-! The ordinary chart pullback is independent of auxiliary small-cover data. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M : TopCat.{0}} [T2Space M] [CompactSpace M] {ι E : Type} [NormedAddCommGroup E]
  (U : ι → Opens M) (hU : ∀ x, ∃ i, x ∈ U i) (f : singularCechDiagonal U ⟶ topBar E)

include hU in
/-- One morphism on the original singular cohomology satisfies the restriction formula
for every subordinate cover and every valid assignment of vertex labels. -/
theorem existsUnique_chartClassifierPullback (d : ℕ) :
    ∃! P : (SSet.toTop.obj (topBar E)).singularCohomology R₂ F₂ R₂ d ⟶
        M.singularCohomology R₂ F₂ R₂ d,
      ∀ (a : M → ι) (V : M → Opens M), (∀ x, x ∈ V x) →
        ∀ ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p),
        P ≫ simplexModTwoPullback (M.smallSingularSubcomplex (fun x => (V x : Set M))).ι d =
          simplexModTwoPullback
            ((vertexCechMap U V a ha ≫ f) ≫ sSetTopAdj.unit.app (topBar E)) d := by
  obtain ⟨a, V, hV, ha⟩ := exists_vertex_cover_refinement U hU
  let F := vertexClassifierPullback V hV d (vertexCechMap U V a ha ≫ f)
  refine ⟨F, ?_, ?_⟩
  · intro b W hW hb
    dsimp only [F]
    rw [vertexClassifierPullback_independent U V W hV hW a b ha hb f d]
    exact vertexClassifierPullback_restrict W hW d _
  · intro P hP
    apply (cancel_mono (vertexSmallRestrictionIso V hV d).hom).mp
    rw [vertexSmallRestrictionIso_hom, hP a V hV ha]
    exact (vertexClassifierPullback_restrict V hV d _).symm

/-- The transfer on ordinary cohomology with all auxiliary small-cover choices eliminated. -/
def chartClassifierPullback (d : ℕ) :
    (SSet.toTop.obj (topBar E)).singularCohomology R₂ F₂ R₂ d ⟶ M.singularCohomology R₂ F₂ R₂ d :=
  (existsUnique_chartClassifierPullback U hU f d).exists.choose

theorem chartClassifierPullback_eq (d : ℕ) (V : M → Opens M) (hV : ∀ x, x ∈ V x)
    (a : M → ι) (ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p)) :
    chartClassifierPullback U hU f d =
      vertexClassifierPullback V hV d (vertexCechMap U V a ha ≫ f) := by
  apply (cancel_mono (vertexSmallRestrictionIso V hV d).hom).mp
  rw [vertexSmallRestrictionIso_hom, vertexClassifierPullback_restrict]
  exact (existsUnique_chartClassifierPullback U hU f d).exists.choose_spec a V hV ha

end Smoothability
