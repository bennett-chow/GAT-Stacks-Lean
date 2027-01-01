import Continuation.KirbySiebenmannCechBar.Tuple
import Continuation.KirbySiebenmannCechBar.Rows
import Smoothability.Topology.CechNerveNaturality
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! Native singular Čech simplices evaluated by the transitions of a full diagonal chart atlas. -/
noncomputable section
open CategoryTheory CategoryTheory.Functor TopologicalSpace Opposite Set
open scoped Simplicial
namespace Smoothability
universe u
variable {B : TopCat.{u}} {ι : Type u}

/-- The diagonal of the original Čech nerve followed levelwise by the singular functor. -/
def singularCechDiagonal (U : ι → Opens B) : SSet.{u} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ uncurry.obj ((TauCeti.TopCat.openCoverArrow U).cechNerve ⋙
    TopCat.toSSet)

def singularCechParameter (U : ι → Opens B) (n : SimplexCategory)
    (x : (singularCechDiagonal U).obj (op n)) :
    C(SimplexCategory.toTop₀.obj n, CechNerveSpace U n.len) :=
  (CechNerveSpace U n.len).toSSetObjEquiv (op n) x

theorem singularCechParameter_map (U : ι → Opens B) {m n : SimplexCategory} (θ : m ⟶ n)
    (x : (singularCechDiagonal U).obj (op n)) (t : SimplexCategory.toTop₀.obj m) :
    singularCechParameter U m ((singularCechDiagonal U).map θ.op x) t =
      cechNerveMap U θ.toOrderHom (singularCechParameter U n x (SimplexCategory.toTop₀.map θ t)) :=
  rfl

variable {X E : Type u} [TopologicalSpace X] [NormedAddCommGroup E]
  {s : C(B, X)} {π : C(X, B)} (N : Opens X) (c : ι → TopologicalMicrobundleChart E s π)
  (hc : ∀ i, (c i).FillsOverBase N)

private abbrev U := fun i => (c i).baseSet

/-- A simplex of the actual Čech nerve gives a simplex of the TOP diagonal bar. -/
def chartCechBarSimplex (n : SimplexCategory) (x : (singularCechDiagonal (U c)).obj (op n)) :
    (TopologicalHomeomorphismFamily.topBar E).obj (op n) :=
  let z := singularCechParameter (U c) n x
  let p : SimplexCategory.toTop₀.obj n := Classical.arbitrary _
  let a := fun i => (cechNerveComponent (U c) n.len i (z p)).1
  let W : Opens B := ⟨cechOverlap (fun j => (U c j : Set B)) a, cechOverlap_isOpen (U c) a⟩
  TopologicalHomeomorphismFamily.fullAtlasBarRow N n W (fun i => c (a i)) (fun i => hc (a i))
    (fun i _ hy => hy i) (cechOverlapLift (U c) z p)

theorem chartCechBarSimplex_arrow (n : SimplexCategory)
    (x : (singularCechDiagonal (U c)).obj (op n)) (i j : Fin (n.len + 1)) (hij : i ≤ j)
    (t : SimplexCategory.toTop₀.obj n) (v : E) :
    let z := singularCechParameter (U c) n x
    let y := cechNerveBase (U c) n.len (z t)
    let a := fun k => (cechNerveComponent (U c) n.len k (z t)).1
    let row : ComposableArrows
        (SingleObj ((TopologicalHomeomorphismFamily.simplicial E).obj (op n))) n.len :=
      chartCechBarSimplex N c hc n x
    let arrow : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) E :=
      row.map (homOfLE hij)
    arrow.homeomorph (t, v) = (t, ((c (a j)).chart ((c (a i)).chart.symm (y, v))).2) := by
  let z := singularCechParameter (U c) n x
  let p : SimplexCategory.toTop₀.obj n := Classical.arbitrary _
  let a (k) := (cechNerveComponent (U c) n.len k (z p)).1
  change (t, ((c (a j)).chart ((c (a i)).chart.symm (cechNerveBase (U c) n.len (z t), v))).2) = _
  dsimp only [a]
  rw [cech_indices_eq_at (U c) z i p t, cech_indices_eq_at (U c) z j p t]

end Smoothability
