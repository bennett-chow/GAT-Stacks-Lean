import Continuation.KirbySiebenmannActionGroupoid.Fiber
import Continuation.KirbySiebenmannClassifyingPair.Inclusion

/-! The finite action-bar comparison under the original stabilization of TOP families and cosets. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily

variable (F V : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem stabilize_smul_coset (n : SimplexCategory)
    (g : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F) (q : topPLCosets F n) :
    (topPLCosetStabilization F V).app (op n) (g • q) = (stabilize V g) •
      (show topPLCosets (F × V) n from (topPLCosetStabilization F V).app (op n) q) := by
  refine QuotientGroup.induction_on q fun x => ?_
  exact congrArg (QuotientGroup.mk (s := simplexPLSubgroup (F × V) n)) ((stabilize V).map_mul g x)

private def actionStabilize (n : SimplexCategory) :
    topPLActionCategory F n ⥤ topPLActionCategory (F × V) n where
  obj x := ActionCategory.objEquiv _ _ ((topPLCosetStabilization F V).app (op n) x.back)
  map {x _} a := Functor.Elements.homMk (stabilize V a.hom)
    ((stabilize_smul_coset F V n a.hom x.back).symm.trans
      (congrArg ((topPLCosetStabilization F V).app (op n)) a.map_val))
  map_id _ := Functor.Elements.hom_ext ((stabilize V).map_one)
  map_comp a b := Functor.Elements.hom_ext ((stabilize V).map_mul b.hom a.hom)

/-- The action-groupoid diagram stabilizes on its actual coset objects and on each
original TOP arrow, fixing all added coordinates. -/
def actionDiagramStabilization : topPLActionDiagram F ⟶ topPLActionDiagram (F × V) where
  app n := (actionStabilize F V n.unop).toCatHom
  naturality := by
    intro n m f
    apply Cat.Hom.ext
    apply cosetActionFunctor_ext
    · intro x
      exact ConcreteCategory.congr_hom ((topPLCosetStabilization F V).naturality f) x.back
    · intro _ _ a
      exact stabilize_pullback V (SimplexCategory.toTop₀.map f.unop).hom a.hom

/-- The corresponding stabilization on the diagonal action-groupoid bar. -/
def actionBarStabilization : topPLActionBar F ⟶ topPLActionBar (F × V) :=
  diagonalCategoryNerve.map (actionDiagramStabilization F V)

private theorem actionDiagramStabilization_projection :
    actionDiagramStabilization F V ≫ actionDiagramProjection (F × V) =
      actionDiagramProjection F ≫ Functor.whiskerRight (simplicialStabilization F V)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat) := by
  apply NatTrans.ext
  funext n
  apply Cat.Hom.ext
  rfl

/-- Stabilizing an action-bar simplex and then forgetting its cosets stabilizes exactly
the original simplex in the TOP diagonal bar. -/
theorem actionBarStabilization_projection :
    actionBarStabilization F V ≫ actionBarProjection (F × V) =
      actionBarProjection F ≫ topBarStabilization F V := by
  change diagonalCategoryNerve.map _ ≫ diagonalCategoryNerve.map _ =
    diagonalCategoryNerve.map _ ≫ diagonalCategoryNerve.map
      (Functor.whiskerRight (simplicialStabilization F V) (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  rw [← Functor.map_comp, ← Functor.map_comp, actionDiagramStabilization_projection]

private theorem plToActionDiagram_stabilization :
    plToActionDiagram F ≫ actionDiagramStabilization F V =
      Functor.whiskerRight (plSimplicialStabilization (F := F) V)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat) ≫ plToActionDiagram (F × V) := by
  apply NatTrans.ext
  funext n
  apply Cat.Hom.ext
  apply cosetActionFunctor_ext
  · intro _
    exact congrArg (QuotientGroup.mk (s := simplexPLSubgroup (F × V) n.unop))
      ((stabilize (P := SimplexCategory.toTop₀.obj n.unop) (F := F) V).map_one)
  · intro _ _ _
    rfl

/-- The comparison from the genuine PL bar to the action bar commutes with stabilization. -/
theorem plBarToActionBar_stabilization :
    plBarToActionBar F ≫ actionBarStabilization F V =
      plBarStabilization F V ≫ plBarToActionBar (F × V) := by
  change diagonalCategoryNerve.map _ ≫ diagonalCategoryNerve.map _ =
    diagonalCategoryNerve.map (Functor.whiskerRight (plSimplicialStabilization (F := F) V)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ≫ diagonalCategoryNerve.map _
  rw [← Functor.map_comp, ← Functor.map_comp, plToActionDiagram_stabilization]

/-- The action-bar strict fiber inherits exactly the previously constructed stabilization
of the actual left-coset simplicial sets. -/
theorem actionBarStabilization_on_cosets :
    cosetToActionBar F ≫ actionBarStabilization F V =
      topPLCosetStabilization F V ≫ cosetToActionBar (F × V) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro q
  apply cosetActionFunctor_ext
  · intro _
    rfl
  · intro _ _ _
    exact (stabilize (P := SimplexCategory.toTop₀.obj n.unop) (F := F) V).map_one

end Smoothability.TopologicalHomeomorphismFamily
