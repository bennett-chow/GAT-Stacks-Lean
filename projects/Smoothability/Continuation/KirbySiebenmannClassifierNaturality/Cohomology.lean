import Continuation.KirbySiebenmannClassifierNaturality.Vertex

/-! Naturality of the chart-cover transfer on ordinary singular cohomology. -/
noncomputable section
open CategoryTheory TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {A B : TopCat.{0}} [T2Space A] [CompactSpace A] [T2Space B] [CompactSpace B]
  {ι E : Type} [NormedAddCommGroup E] (g : A ⟶ B) (U : ι → Opens B)
  (hU : ∀ y, ∃ i, y ∈ U i) (f : singularCechDiagonal U ⟶ topBar E)

theorem chartClassifierPullback_preimage (d : ℕ) :
    chartClassifierPullback (fun i => classifierPreimageOpen g (U i)) (fun x => hU (g x))
        (singularCechCoveredMap g (fun i => classifierPreimageOpen g (U i)) U id
          (fun _ _ hx => hx) ≫ f) d =
      chartClassifierPullback U hU f d ≫ TopCat.singularCohomologyMap g d := by
  obtain ⟨a, V, hV, ha⟩ := exists_vertex_cover_refinement U hU
  let W (i : ι) := classifierPreimageOpen g (U i)
  let Z (x : A) := classifierPreimageOpen g (V (g x))
  let b (x : A) := a (g x)
  have hZ (x : A) : x ∈ Z x := hV (g x)
  have hb (x p : A) (hp : p ∈ Z x) : (Z x : Set A) ⊆ W (b p) :=
    fun _ hy => ha (g x) (g p) hp hy
  let r := singularCechCoveredMap g W U id (fun _ _ hx => hx)
  change chartClassifierPullback W _ (r ≫ f) d = _
  have hW (x : A) : ∃ i, x ∈ W i := hU (g x)
  refine (chartClassifierPullback_eq W hW (r ≫ f) d Z hZ b hb).trans ?_
  refine Eq.trans ?_ (congrArg (fun k => k ≫ TopCat.singularCohomologyMap g d)
    (chartClassifierPullback_eq U hU f d V hV a ha).symm)
  apply (cancel_mono (vertexSmallRestrictionIso Z hZ d).hom).mp
  rw [vertexSmallRestrictionIso_hom, vertexClassifierPullback_restrict]
  change _ = (vertexClassifierPullback V hV d _ ≫ simplexModTwoPullback (TopCat.toSSet.map g) d) ≫ _
  rw [Category.assoc (vertexClassifierPullback V hV d _), ← simplexModTwoPullback_comp,
    ← vertexSmallCoveredMap_comp g V,
    simplexModTwoPullback_comp (vertexSmallCoveredMap g V),
    ← Category.assoc (vertexClassifierPullback V hV d _), vertexClassifierPullback_restrict V]
  rw [← simplexModTwoPullback_comp]
  apply congrArg (fun k => simplexModTwoPullback k d)
  have h := vertexCechMap_coveredMap g U V a ha
  change vertexCechMap W Z b hb ≫ r = _ at h
  simp only [Category.assoc]
  rw [← Category.assoc (vertexCechMap W Z b hb), h, Category.assoc]

end Smoothability
