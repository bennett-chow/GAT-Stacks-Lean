import Continuation.KirbySiebenmannVertexIndependence.Cohomology

/-! Comparison of different subordinate covers on the original singular cohomology. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {M : TopCat.{0}} {ι E : Type} [NormedAddCommGroup E]
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- Inclusion of the actual small singular simplices under shrinking the cover. -/
def vertexSmallInclusion (V W : M → Opens M) (h : ∀ x, V x ≤ W x) :
    vertexSmallSingularSet V ⟶ vertexSmallSingularSet W :=
  M.smallSingularSubcomplexMap (fun x => (V x : Set M)) (fun x => (W x : Set M))
    (𝟙 M) id (fun x _ hx => h x hx)

theorem vertexSmallInclusion_comp (V W : M → Opens M) (h : ∀ x, V x ≤ W x) :
    vertexSmallInclusion V W h ≫ (M.smallSingularSubcomplex (fun x => (W x : Set M))).ι =
      (M.smallSingularSubcomplex (fun x => (V x : Set M))).ι := rfl

theorem vertexCechMap_refine (U : ι → Opens M) (V W : M → Opens M) (h : ∀ x, V x ≤ W x)
    (a : M → ι) (ha : ∀ x p, p ∈ W x → (W x : Set M) ⊆ U (a p)) :
    vertexSmallInclusion V W h ≫ vertexCechMap U W a ha =
      vertexCechMap U V a (fun x p hp => (h x).trans (ha x p (h x hp))) := rfl

private theorem pullback_refine (V W : M → Opens M) (hV : ∀ x, x ∈ V x) (hW : ∀ x, x ∈ W x)
    (h : ∀ x, V x ≤ W x) (f : vertexSmallSingularSet W ⟶ topBar E) (d : ℕ) :
    vertexClassifierPullback W hW d f =
      vertexClassifierPullback V hV d (vertexSmallInclusion V W h ≫ f) := by
  apply (cancel_mono (vertexSmallRestrictionIso V hV d).hom).mp
  rw [vertexSmallRestrictionIso_hom, vertexClassifierPullback_restrict]
  rw [← vertexSmallInclusion_comp V W h, simplexModTwoPullback_comp, ← Category.assoc,
    vertexClassifierPullback_restrict, Category.assoc (vertexSmallInclusion V W h),
    simplexModTwoPullback_comp (vertexSmallInclusion V W h)]

/-- Any two subordinate covers and vertex-label assignments give the same original
cohomology pullback for the given map from the original chart-cover nerve. -/
theorem vertexClassifierPullback_independent (U : ι → Opens M) (V W : M → Opens M)
    (hV : ∀ x, x ∈ V x) (hW : ∀ x, x ∈ W x) (a b : M → ι)
    (ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p))
    (hb : ∀ x p, p ∈ W x → (W x : Set M) ⊆ U (b p)) (f : singularCechDiagonal U ⟶ topBar E)
    (d : ℕ) : vertexClassifierPullback V hV d (vertexCechMap U V a ha ≫ f) =
      vertexClassifierPullback W hW d (vertexCechMap U W b hb ≫ f) := by
  let Z (x : M) := V x ⊓ W x
  have hZ (x : M) : x ∈ Z x := ⟨hV x, hW x⟩
  have hZV (x : M) : Z x ≤ V x := inf_le_left
  have hZW (x : M) : Z x ≤ W x := inf_le_right
  rw [pullback_refine Z V hZ hV hZV, pullback_refine Z W hZ hW hZW,
    ← Category.assoc, ← Category.assoc, vertexCechMap_refine, vertexCechMap_refine]
  exact vertexClassifierPullback_change_labels U Z hZ a b _ _ f d

end Smoothability
