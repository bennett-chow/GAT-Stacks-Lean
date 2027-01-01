import Continuation.KirbySiebenmannSmallClassifier.Cover
import Continuation.KirbySiebenmannCechBar.Diagonal
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains

/-! A native vertex-labelled map from subordinate singular simplices to the original Čech nerve. -/
noncomputable section
open CategoryTheory Convexity Set TopologicalSpace Opposite
open scoped Simplicial
namespace Smoothability
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M) (V : M → Opens M) (a : M → ι)
  (ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p))

abbrev vertexSmallSingularSet := (M.smallSingularSubcomplex (fun x => (V x : Set M))).toSSet

private abbrev vertexParameter {n : SimplexCategory} (σ : C(SimplexCategory.toTop₀.obj n, M))
    (i : Fin (n.len + 1)) : M := σ (StdSimplex.single i)

include ha in
/-- All selected vertex charts contain the complete image of a small singular simplex. -/
theorem smallSimplex_mem_vertexCharts {n : SimplexCategory}
    (σ : (vertexSmallSingularSet V).obj (op n))
    (t : SimplexCategory.toTop₀.obj n) (i : Fin (n.len + 1)) :
    let f := M.toSSetObjEquiv (op n) σ.val
    f t ∈ U (a (vertexParameter f i)) := by
  obtain ⟨x, hx⟩ := σ.property
  exact ha x _ (hx ⟨_, rfl⟩) (hx ⟨t, rfl⟩)

def vertexOverlapSimplex {n : SimplexCategory} (σ : (vertexSmallSingularSet V).obj (op n)) :
    C(SimplexCategory.toTop₀.obj n, CechNerveSpace U n.len) :=
  let f := M.toSSetObjEquiv (op n) σ.val
  let b := fun i => a (vertexParameter f i)
  let g : C(SimplexCategory.toTop₀.obj n, ↥(cechOverlap (fun j => (U j : Set M)) b)) :=
    ⟨fun t => ⟨f t, smallSimplex_mem_vertexCharts U V a ha σ t⟩, f.continuous.subtype_mk _⟩
  (cechOverlapToNerve U b).hom.comp g

theorem vertexOverlap_base {n : SimplexCategory} (σ : (vertexSmallSingularSet V).obj (op n))
    (t : SimplexCategory.toTop₀.obj n) :
    cechNerveBase U n.len (vertexOverlapSimplex U V a ha σ t) = M.toSSetObjEquiv (op n) σ.val t :=
  cechOverlapToNerve_base U _ _

theorem vertexOverlap_component {n : SimplexCategory} (σ : (vertexSmallSingularSet V).obj (op n))
    (t : SimplexCategory.toTop₀.obj n) (i : Fin (n.len + 1)) :
    (cechNerveComponent U n.len i (vertexOverlapSimplex U V a ha σ t)).1 =
      a (vertexParameter (M.toSSetObjEquiv (op n) σ.val) i) :=
  congrArg Sigma.fst (cechOverlapToNerve_component U _ _ i)

end Smoothability
