import Continuation.KirbySiebenmannSmallClassifier.Vertex
import Continuation.KirbySiebenmannCechBar.Map

/-! Subordinate singular simplices choose a Čech lift through their actual vertices. -/
noncomputable section
open CategoryTheory Convexity Set TopologicalSpace Opposite
open scoped Simplicial
namespace Smoothability
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M) (V : M → Opens M) (a : M → ι)
  (ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p))

theorem cech_points_eq_of_components {n : ℕ} {x y : CechNerveSpace U n}
    (hb : cechNerveBase U n x = cechNerveBase U n y)
    (hi : ∀ i, (cechNerveComponent U n i x).1 = (cechNerveComponent U n i y).1) : x = y := by
  rw [← cechOverlapToNerve_recover U n x, ← cechOverlapToNerve_recover U n y]
  exact cechOverlap_congr_of_point U (funext hi) _ _ hb

/-- Lifting by the actual vertex values commutes with all simplex operators. -/
def vertexCechMap : vertexSmallSingularSet V ⟶ singularCechDiagonal U where
  app n := ↾fun σ => ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).symm
    (vertexOverlapSimplex U V a ha σ)
  naturality m n θ := by
    ext σ
    apply ((CechNerveSpace U n.unop.len).toSSetObjEquiv n).injective
    ext t
    change vertexOverlapSimplex U V a ha ((vertexSmallSingularSet V).map θ σ) t =
      cechNerveMap U θ.unop.toOrderHom
        (vertexOverlapSimplex U V a ha σ (SimplexCategory.toTop₀.map θ.unop t))
    apply cech_points_eq_of_components
    · rw [vertexOverlap_base, cechNerveMap_base, vertexOverlap_base]
      rfl
    · intro i
      rw [vertexOverlap_component, cechNerveMap_component, vertexOverlap_component]
      apply congrArg a
      change (M.toSSetObjEquiv m σ.val) (StdSimplex.map θ.unop (StdSimplex.single i)) = _
      rw [StdSimplex.map_single]
      rfl

theorem vertexCechMap_ambient (n : SimplexCategory) (σ : (vertexSmallSingularSet V).obj (op n))
    (t : SimplexCategory.toTop₀.obj n) :
    cechNerveBase U n.len (singularCechParameter U n ((vertexCechMap U V a ha).app (op n) σ) t) =
      M.toSSetObjEquiv (op n) σ.val t := vertexOverlap_base U V a ha σ t

end Smoothability
