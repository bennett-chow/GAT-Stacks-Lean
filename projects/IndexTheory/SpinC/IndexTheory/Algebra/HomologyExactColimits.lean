import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Category.ModuleCat.AB

/-! # Homology commutes with exact colimits

The natural homology functor preserves every shape of colimit that is exact in the
coefficient category. In particular, module-valued homology preserves arbitrary coproducts.
-/

noncomputable section
open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

variable {J C : Type*} [Category* J] [Category* C] [Abelian C]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

private def homologyColimitCoconeIsColimit (F : J ⥤ ShortComplex C) :
    IsColimit ((homologyFunctor C).mapCocone (colimitCocone F)) := by
  let S := (functorEquivalence J C).inverse.obj F
  let e : F ⋙ homologyFunctor C ≅ S.homology :=
    NatIso.ofComponents (fun j => S.mapHomologyIso ((evaluation J C).obj j)) (by
      intro j j' f
      change homologyMap (S.mapNatTrans ((evaluation J C).map f)) ≫
          (S.mapHomologyIso ((evaluation J C).obj j')).hom =
        (S.mapHomologyIso ((evaluation J C).obj j)).hom ≫ S.homology.map f
      rw [homologyMap_mapNatTrans]
      simp)
  refine IsColimit.ofIsoColimit
    ((IsColimit.precomposeHomEquiv e _).2 (colimit.isColimit S.homology))
    (Cocone.ext (S.mapHomologyIso (colim (J := J) (C := C))).symm ?_)
  intro j
  let τ : (evaluation J C).obj j ⟶ colim :=
    { app := fun K => colimit.ι K j
      naturality := fun K L f => by simp }
  change ((S.mapHomologyIso ((evaluation J C).obj j)).hom ≫
      τ.app S.homology) ≫ (S.mapHomologyIso (colim (J := J) (C := C))).inv =
    homologyMap (S.mapNatTrans τ)
  rw [Category.assoc]
  exact (homologyMap_mapNatTrans S τ).symm

/-- Homology of short complexes preserves colimits of every exact colimit shape. -/
theorem homologyFunctor_preservesColimitsOfShape_of_exactColimits :
    PreservesColimitsOfShape J (homologyFunctor C) :=
  ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
    (isColimitColimitCocone F) (homologyColimitCoconeIsColimit F)⟩

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {J C : Type*} [Category* J] [Category* C] [Abelian C]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  {ι : Type*} (c : ComplexShape ι) (i : ι)

omit [HasExactColimitsOfShape J C] in
private theorem shortComplexFunctor_preservesColimitsOfShape :
    PreservesColimitsOfShape J (shortComplexFunctor C c i) := by
  refine ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
    (colimit.isColimit F) (ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_)⟩
  · change IsColimit ((eval C c (c.prev i)).mapCocone (colimit.cocone F))
    exact isColimitOfPreserves _ (colimit.isColimit F)
  · change IsColimit ((eval C c i).mapCocone (colimit.cocone F))
    exact isColimitOfPreserves _ (colimit.isColimit F)
  · change IsColimit ((eval C c (c.next i)).mapCocone (colimit.cocone F))
    exact isColimitOfPreserves _ (colimit.isColimit F)

/-- Homology in every degree commutes with colimits of every exact colimit shape. -/
theorem homologyFunctor_preservesColimitsOfShape_of_exactColimits :
    PreservesColimitsOfShape J (homologyFunctor C c i) := by
  let := ShortComplex.homologyFunctor_preservesColimitsOfShape_of_exactColimits
    (J := J) (C := C)
  let := shortComplexFunctor_preservesColimitsOfShape (J := J) (C := C) c i
  change PreservesColimitsOfShape J (shortComplexFunctor C c i ⋙ ShortComplex.homologyFunctor C)
  infer_instance

end HomologicalComplex
