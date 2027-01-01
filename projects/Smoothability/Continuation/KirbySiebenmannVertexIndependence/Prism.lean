import Continuation.KirbySiebenmannSmallClassifier.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! A change of vertex labels on subordinate original singular simplices. -/
noncomputable section
open CategoryTheory Convexity Set TopologicalSpace Opposite
open scoped Simplicial
namespace Smoothability
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M) (V : M → Opens M)
  (a b : M → ι) (ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p))
  (hb : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (b p))

private def mixedParameter {n : SimplexCategory} (σ : (vertexSmallSingularSet V).obj (op n))
    (e : (Δ[1] : SSet).obj (op n)) : C(SimplexCategory.toTop₀.obj n, CechNerveSpace U n.len) :=
  let f := M.toSSetObjEquiv (op n) σ.val
  let c (i : Fin (n.len + 1)) :=
    if SSet.stdSimplex.asOrderHom e i = 0 then a (f (StdSimplex.single i))
    else b (f (StdSimplex.single i))
  let g : C(SimplexCategory.toTop₀.obj n, ↥(cechOverlap (fun i => (U i : Set M)) c)) :=
    ⟨fun t => ⟨f t, fun i => by
      change f t ∈ U (if _ then _ else _)
      split_ifs
      · exact smallSimplex_mem_vertexCharts U V a ha σ t i
      · exact smallSimplex_mem_vertexCharts U V b hb σ t i⟩, f.continuous.subtype_mk _⟩
  (cechOverlapToNerve U c).hom.comp g

private theorem mixed_base {n : SimplexCategory} (σ : (vertexSmallSingularSet V).obj (op n))
    (e : (Δ[1] : SSet).obj (op n)) (t : SimplexCategory.toTop₀.obj n) :
    cechNerveBase U n.len (mixedParameter U V a b ha hb σ e t) = M.toSSetObjEquiv (op n) σ.val t :=
  cechOverlapToNerve_base U _ _

private theorem mixed_label {n : SimplexCategory} (σ : (vertexSmallSingularSet V).obj (op n))
    (e : (Δ[1] : SSet).obj (op n)) (t : SimplexCategory.toTop₀.obj n) (i : Fin (n.len + 1)) :
    (cechNerveComponent U n.len i (mixedParameter U V a b ha hb σ e t)).1 =
      (if SSet.stdSimplex.asOrderHom e i = 0 then a else b)
        (M.toSSetObjEquiv (op n) σ.val (StdSimplex.single i)) := by
  change (cechNerveComponent U n.len i (cechOverlapToNerve U _ _)).1 = _
  rw [cechOverlapToNerve_component]
  change (if SSet.stdSimplex.asOrderHom e i = 0 then _ else _) = _
  split_ifs <;> rfl

/-- Vertex-by-vertex interpolation is a simplicial homotopy over the same original
singular simplex. It uses joint containment in the two chosen chart labels. -/
def vertexChoiceHomotopy : SSet.Homotopy (vertexCechMap U V a ha) (vertexCechMap U V b hb) where
  h := {
    app n := ↾fun z => ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).symm
      (mixedParameter U V a b ha hb z.1 z.2)
    naturality := by
      intro m n θ
      apply ConcreteCategory.hom_ext
      intro z
      apply ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).injective
      ext t
      change mixedParameter U V a b ha hb ((vertexSmallSingularSet V).map θ z.1)
          ((Δ[1] : SSet).map θ z.2) t =
        cechNerveMap U θ.unop.toOrderHom
          (mixedParameter U V a b ha hb z.1 z.2 (SimplexCategory.toTop₀.map θ.unop t))
      apply cech_points_eq_of_components
      · rw [mixed_base, cechNerveMap_base, mixed_base]
        rfl
      · intro i
        rw [mixed_label, cechNerveMap_component, mixed_label]
        apply congrArg (if SSet.stdSimplex.asOrderHom z.2 (θ.unop.toOrderHom i) = 0 then a else b)
        change M.toSSetObjEquiv m z.1.val (StdSimplex.map θ.unop (StdSimplex.single i)) = _
        rw [StdSimplex.map_single]
        rfl }
  h₀ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    apply ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).injective
    ext t
    apply cech_points_eq_of_components
    · exact (mixed_base U V a b ha hb σ _ t).trans (vertexOverlap_base U V a ha σ t).symm
    · intro i
      exact (mixed_label U V a b ha hb σ _ t i).trans (vertexOverlap_component U V a ha σ t i).symm
  h₁ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    apply ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).injective
    ext t
    apply cech_points_eq_of_components
    · exact (mixed_base U V a b ha hb σ _ t).trans (vertexOverlap_base U V b hb σ t).symm
    · intro i
      exact (mixed_label U V a b ha hb σ _ t i).trans (vertexOverlap_component U V b hb σ t i).symm
  rel := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.property

end Smoothability
