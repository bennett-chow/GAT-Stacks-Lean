import Continuation.KirbySiebenmannLinearBar.Families
import Continuation.KirbySiebenmannCechBar.Map

/-! Exact lifting of native TOP-bar maps with fiberwise-linear labels. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
universe u
variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem injective_nerve_rows {A B : GrpCat.{u}} (f : A ⟶ B)
    (hf : Function.Injective f) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((groupNerve.map f).app n) := by
  intro x y h
  apply ComposableArrows.ext (F := x) (G := y) (fun _ => rfl)
  intro i hi
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hf (congrArg (fun z : ComposableArrows (SingleObj B) n.unop.len => z.map' i (i + 1)) h)

theorem fiberLinearBarInclusion_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((fiberLinearBarInclusion F).app n) :=
  injective_nerve_rows ((linearSimplicialInclusion F).app n) Subtype.val_injective n

private def liftLinearRow (n : SimplexCategory) (b : (topBar F).obj (op n))
    (h : ∀ (i j : Fin (n.len + 1)) (hij : i ≤ j),
      chartBarArrow b i j hij ∈ fiberLinearSubgroup F (SimplexCategory.toTop₀.obj n)) :
    (fiberLinearBar F).obj (op n) :=
  let r : ComposableArrows (SingleObj ((simplicial F).obj (op n))) n.len := b
  show ComposableArrows (SingleObj ((linearSimplicial F).obj (op n))) n.len from
  { obj := fun _ => SingleObj.star _
    map := fun {i j} a => (⟨r.map a, h i j (leOfHom a)⟩ :
      fiberLinearSubgroup F (SimplexCategory.toTop₀.obj n))
    map_id := fun i => Subtype.ext (r.map_id i)
    map_comp := fun a b => Subtype.ext (r.map_comp a b) }

private theorem include_liftLinearRow (n : SimplexCategory) (b : (topBar F).obj (op n))
    (h : ∀ (i j : Fin (n.len + 1)) (hij : i ≤ j),
      chartBarArrow b i j hij ∈ fiberLinearSubgroup F (SimplexCategory.toTop₀.obj n)) :
    (fiberLinearBarInclusion F).app (op n) (liftLinearRow F n b h) = b := by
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

/-- A TOP-bar map whose original arrows are linear on every fiber lifts uniquely through
the genuine simplicial inclusion. Its composite is the specified original map. -/
theorem existsUnique_fiberLinearBar_lift {X : SSet.{u}} (f : X ⟶ topBar F)
    (h : ∀ (n : SimplexCategory) (x : X.obj (op n)) (i j : Fin (n.len + 1)) (hij : i ≤ j),
      chartBarArrow (f.app (op n) x) i j hij ∈
        fiberLinearSubgroup F (SimplexCategory.toTop₀.obj n)) :
    ∃! g : X ⟶ fiberLinearBar F, g ≫ fiberLinearBarInclusion F = f := by
  apply unique_sset_lift f (fiberLinearBarInclusion F) (fiberLinearBarInclusion_injective F)
  intro n x
  exact ⟨liftLinearRow F n.unop (f.app n x) (h n.unop x), include_liftLinearRow F n.unop _ _⟩

end Smoothability.TopologicalHomeomorphismFamily
