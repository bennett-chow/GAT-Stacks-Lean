import Continuation.KirbySiebenmannSimplicialPL.Families
import Smoothability.Topology.TopologicalHomeomorphismSimplicial
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The joint-PL simplicial subgroup of the original standard-simplex homeomorphism families. -/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The degreewise subgroup uses the actual barycentric embedding of the original
topological simplex in its affine coordinate space. -/
def simplexPLSubgroup (n : SimplexCategory) :
    Subgroup (TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F) :=
  plSubgroup (fun t : StdSimplex ℝ (Fin (n.len + 1)) => (t.weights : Fin (n.len + 1) → ℝ))

/-- Each original simplex operator preserves joint PL regularity on the source simplex.
Its action on barycentric coordinates is the linear direct image of the original weights. -/
theorem simplexPullback_mem_plSubgroup {m n : SimplexCategory} (f : m ⟶ n)
    {e : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F}
    (he : e ∈ simplexPLSubgroup F n) :
    pullback (SimplexCategory.toTop₀.map f).hom e ∈ simplexPLSubgroup F m := by
  let L := (FunOnFinite.linearMap ℝ ℝ f.toOrderHom).toContinuousLinearMap
  apply pullback_mem_plSubgroup L _ he
  intro q
  change ((Finsupp.linearEquivFunOnFinite ℝ ℝ _)
    (Finsupp.lmapDomain ℝ ℝ f.toOrderHom
      ((Finsupp.linearEquivFunOnFinite ℝ ℝ _).symm (q.weights : Fin (m.len + 1) → ℝ)))) = _
  rw [Finsupp.linearEquivFunOnFinite_symm_coe]
  rfl

private def simplexPLPullback {m n : SimplexCategory} (f : m ⟶ n) :
    simplexPLSubgroup F n →* simplexPLSubgroup F m where
  toFun e := ⟨pullback (SimplexCategory.toTop₀.map f).hom e.1,
    simplexPullback_mem_plSubgroup F f e.2⟩
  map_one' := Subtype.ext ((pullback (SimplexCategory.toTop₀.map f).hom).map_one)
  map_mul' x y := Subtype.ext ((pullback (SimplexCategory.toTop₀.map f).hom).map_mul x.1 y.1)

/-- The simplicial group of the actual jointly PL families in the original topological
simplicial group, with every face and degeneracy given by the original parameter pullback. -/
def plSimplicial : SimplicialObject GrpCat.{u} where
  obj n := GrpCat.of (simplexPLSubgroup F n.unop)
  map f := GrpCat.ofHom (simplexPLPullback F f.unop)
  map_id n := by
    apply GrpCat.ext
    intro e
    apply Subtype.ext
    exact congrArg (fun h : (simplicial F).obj n ⟶ (simplicial F).obj n => h e.1)
      ((simplicial F).map_id n)
  map_comp f g := by
    apply GrpCat.ext
    intro e
    apply Subtype.ext
    exact congrArg (fun h : (simplicial F).obj _ ⟶ (simplicial F).obj _ => h e.1)
      ((simplicial F).map_comp f g)

/-- The forgetful natural transformation is literal subgroup inclusion in every degree. -/
def plSimplicialInclusion : plSimplicial F ⟶ simplicial F where
  app n := GrpCat.ofHom (simplexPLSubgroup F n.unop).subtype
  naturality _ _ _ := by
    apply GrpCat.ext
    intro _
    rfl

/-- The original total homeomorphism is preserved by the simplicial inclusion. -/
theorem plSimplicialInclusion_apply (n : SimplexCategory) (e : simplexPLSubgroup F n)
    (t : SimplexCategory.toTop₀.obj n) (v : F) :
    ((plSimplicialInclusion F).app (.op n) e).homeomorph (t, v) = e.1.homeomorph (t, v) := rfl

end Smoothability.TopologicalHomeomorphismFamily
