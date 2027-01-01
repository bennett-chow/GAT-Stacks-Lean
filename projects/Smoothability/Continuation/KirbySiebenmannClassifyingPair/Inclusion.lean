import Continuation.KirbySiebenmannClassifyingPair.Bar

/-! The diagonal bar inclusion retains the full parameterized transition in every arrow. -/
noncomputable section
open CategoryTheory CategoryTheory.Functor Opposite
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

/-- Forgetting the PL proof changes none of the arrows of a bar simplex. -/
theorem plBarInclusion_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((plBarInclusion F).app n) :=
  injective_nerve_rows ((plSimplicialInclusion F).app n) Subtype.val_injective n

variable (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]

def topBarStabilization : topBar F ⟶ topBar (F × V) :=
  diagonalBar.map (simplicialStabilization F V)

def plBarStabilization : plBar F ⟶ plBar (F × V) :=
  diagonalBar.map (plSimplicialStabilization (F := F) V)

/-- The bar comparison commutes with the original stabilization on the fiber model. -/
theorem plBarStabilization_inclusion :
    plBarStabilization F V ≫ plBarInclusion (F × V) =
      plBarInclusion F ≫ topBarStabilization F V := by
  change diagonalBar.map _ ≫ diagonalBar.map _ = diagonalBar.map _ ≫ diagonalBar.map _
  rw [← Functor.map_comp, ← Functor.map_comp, plSimplicialStabilization_inclusion]

end Smoothability.TopologicalHomeomorphismFamily
