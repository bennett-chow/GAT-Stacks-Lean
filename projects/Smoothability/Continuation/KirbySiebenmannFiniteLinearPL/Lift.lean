import Continuation.KirbySiebenmannClassifyingPair.Inclusion
import Continuation.KirbySiebenmannCechBar.Map

/-! Lift a native TOP-bar map through the original subgroup of jointly PL families. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
universe u
variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

private def liftPLRow (n : SimplexCategory) (b : (topBar F).obj (op n))
    (h : ∀ (i j : Fin (n.len + 1)) (hij : i ≤ j),
      chartBarArrow b i j hij ∈ simplexPLSubgroup F n) : (plBar F).obj (op n) :=
  let r : ComposableArrows (SingleObj ((simplicial F).obj (op n))) n.len := b
  show ComposableArrows (SingleObj ((plSimplicial F).obj (op n))) n.len from
  { obj := fun _ => SingleObj.star _
    map := fun {i j} a => (⟨r.map a, h i j (leOfHom a)⟩ : simplexPLSubgroup F n)
    map_id := fun i => Subtype.ext (r.map_id i)
    map_comp := fun a b => Subtype.ext (r.map_comp a b) }

private theorem include_liftPLRow (n : SimplexCategory) (b : (topBar F).obj (op n))
    (h : ∀ (i j : Fin (n.len + 1)) (hij : i ≤ j),
      chartBarArrow b i j hij ∈ simplexPLSubgroup F n) :
    (plBarInclusion F).app (op n) (liftPLRow F n b h) = b := by
  apply chartBar_ext
  intro i j hij t v
  rfl

private theorem unique_sset_lift {X Y Z : SSet.{u}} (f : X ⟶ Z) (I : Y ⟶ Z)
    (hi : ∀ n, Function.Injective (I.app n))
    (hr : ∀ n (x : X.obj n), ∃ y : Y.obj n, I.app n y = f.app n x) :
    ∃! g : X ⟶ Y, g ≫ I = f := by
  choose L hL using hr
  let g : X ⟶ Y :=
    { app := fun n => ↾(L n)
      naturality := by
        intro m n θ
        apply ConcreteCategory.hom_ext
        intro x
        apply hi n
        change I.app n (L n (X.map θ x)) = I.app n (Y.map θ (L m x))
        calc
          _ = f.app n (X.map θ x) := hL n _
          _ = Z.map θ (f.app m x) := ConcreteCategory.congr_hom (f.naturality θ) x
          _ = Z.map θ (I.app m (L m x)) := congrArg (Z.map θ) (hL m x).symm
          _ = _ := (ConcreteCategory.congr_hom (I.naturality θ) (L m x)).symm }
  refine ⟨g, ?_, ?_⟩
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    exact fun x => hL n x
  · intro g' he
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply hi n
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app he n) x).trans (hL n x).symm

/-- A TOP classifying map lifts exactly and uniquely when its original arrows
lie in the actual joint PL simplicial subgroup. -/
theorem existsUnique_plBar_lift {X : SSet.{u}} (f : X ⟶ topBar F)
    (h : ∀ (n : SimplexCategory) (x : X.obj (op n)) (i j : Fin (n.len + 1)) (hij : i ≤ j),
      chartBarArrow (f.app (op n) x) i j hij ∈ simplexPLSubgroup F n) :
    ∃! g : X ⟶ plBar F, g ≫ plBarInclusion F = f := by
  apply unique_sset_lift f (plBarInclusion F) (plBarInclusion_injective F)
  intro n x
  exact ⟨liftPLRow F n.unop (f.app n x) (h n.unop x), include_liftPLRow F n.unop _ _⟩

end Smoothability.TopologicalHomeomorphismFamily
