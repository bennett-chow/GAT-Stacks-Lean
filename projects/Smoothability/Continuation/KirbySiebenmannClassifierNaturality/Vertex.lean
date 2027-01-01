import Continuation.KirbySiebenmannClassifierNaturality.Cover

/-! Vertex lifts of singular simplices commute with the pullback of the original open cover. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace Set
open scoped Simplicial
namespace Smoothability
variable {A B : TopCat.{0}} {ι : Type} (g : A ⟶ B) (U : ι → Opens B)
  (V : B → Opens B) (a : B → ι) (ha : ∀ x p, p ∈ V x → (V x : Set B) ⊆ U (a p))

theorem vertexCechMap_coveredMap :
    vertexCechMap (fun i => classifierPreimageOpen g (U i))
        (fun x => classifierPreimageOpen g (V (g x))) (fun x => a (g x))
        (fun x p hp _ hy => ha (g x) (g p) hp hy) ≫
      singularCechCoveredMap g (fun i => classifierPreimageOpen g (U i)) U id
        (fun _ _ hx => hx) = vertexSmallCoveredMap g V ≫ vertexCechMap U V a ha := by
  let W (i : ι) := classifierPreimageOpen g (U i)
  let Z (x : A) := classifierPreimageOpen g (V (g x))
  let b (x : A) := a (g x)
  have hb (x p : A) (hp : p ∈ Z x) : (Z x : Set A) ⊆ W (b p) :=
    fun _ hy => ha (g x) (g p) hp hy
  have hr (i : ι) : MapsTo g (W i) (U (id i)) := fun _ hx => hx
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  apply ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).injective
  ext t
  change cechCoveredNerveMap W U g id hr _ (vertexOverlapSimplex W Z b hb σ t) =
    vertexOverlapSimplex U V a ha ((vertexSmallCoveredMap g V).app n σ) t
  apply cech_points_eq_of_components
  · rw [cechCoveredNerveMap_base, vertexOverlap_base, vertexOverlap_base]
    rfl
  · intro i
    rw [cechCoveredNerveMap_index, vertexOverlap_component, vertexOverlap_component]
    rfl

end Smoothability
