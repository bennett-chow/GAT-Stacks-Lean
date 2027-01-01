/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Restriction of scalars retains the original cycle and homology classes -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability

/-- The exact-functor homology comparison carries a cycle class to the class of its cycle image. -/
theorem shortComplex_homologyπ_mapHomologyIso
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (S : ShortComplex C) :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [S.leftHomologyData.mapHomologyIso_eq F, S.leftHomologyData.mapCyclesIso_eq F]
  change (S.map F).homologyπ ≫
      (S.leftHomologyData.map F).homologyIso.hom ≫ F.map S.leftHomologyData.homologyIso.inv =
    ((S.leftHomologyData.map F).cyclesIso.hom ≫
      F.map S.leftHomologyData.cyclesIso.inv) ≫ F.map S.homologyπ
  erw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  change (S.leftHomologyData.map F).cyclesIso.hom ≫
      F.map S.leftHomologyData.π ≫ F.map S.leftHomologyData.homologyIso.inv = _
  erw [← Functor.map_comp, ShortComplex.LeftHomologyData.π_comp_homologyIso_inv,
    Functor.map_comp]
  exact (Category.assoc _ _ _).symm


variable (k : Type) [Ring k] {ι : Type} {s : ComplexShape ι}
variable (C : HomologicalComplex (ModuleCat.{0} k) s) (n : ι)

/-- Homology of the restricted complex is restriction of its actual original homology. -/
@[expose] def homologyRestrictIntegerIso :
    (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex s).obj C).homology n ≅
      (ModuleCat.restrictScalars (Int.castRingHom k)).obj (C.homology n) :=
  (C.sc n).mapHomologyIso (ModuleCat.restrictScalars (Int.castRingHom k))

/-- Cycles of the restricted complex are the same original cycles under the canonical map. -/
@[expose] def cyclesRestrictIntegerIso :
    (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex s).obj C).cycles n ≅
      (ModuleCat.restrictScalars (Int.castRingHom k)).obj (C.cycles n) :=
  (C.sc n).mapCyclesIso (ModuleCat.restrictScalars (Int.castRingHom k))

/-- The homology comparison preserves actual cycle representatives. -/
theorem homologyRestrictIntegerIso_homologyπ
    (c : (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex s).obj
      C).cycles n) :
    (homologyRestrictIntegerIso k C n).hom
      ((((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex s).obj C).homologyπ
        n c) = C.homologyπ n ((cyclesRestrictIntegerIso k C n).hom c) :=
  ConcreteCategory.congr_hom
    (shortComplex_homologyπ_mapHomologyIso (ModuleCat.restrictScalars (Int.castRingHom k))
      (C.sc n)) c

/-- The cycles comparison leaves the chain or cochain representative unchanged. -/
theorem cyclesRestrictIntegerIso_iCycles
    (c : (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex s).obj
      C).cycles n) :
    C.iCycles n ((cyclesRestrictIntegerIso k C n).hom c) =
      (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex s).obj
        C).iCycles n c :=
  ConcreteCategory.congr_hom
    ((C.sc n).mapCyclesIso_hom_iCycles (ModuleCat.restrictScalars (Int.castRingHom k))) c

/-- Restriction of coefficients commutes with every actual chain map on homology. -/
theorem homologyRestrictIntegerIso_naturality
    {D : HomologicalComplex (ModuleCat.{0} k) s} (f : C ⟶ D) :
    HomologicalComplex.homologyMap
        (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex s).map f) n ≫
      (homologyRestrictIntegerIso k D n).hom =
      (homologyRestrictIntegerIso k C n).hom ≫
        (ModuleCat.restrictScalars (Int.castRingHom k)).map
          (HomologicalComplex.homologyMap f n) := by
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} k) s n).map f)
    (ModuleCat.restrictScalars (Int.castRingHom k))

end Smoothability
