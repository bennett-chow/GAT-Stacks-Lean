/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeModTwoCochainValues
/-! # The square and its primitives on original relative cochains

The original relative cochain value injection transports the verified cup-two square and
its explicit relative cup-three and mixed-degree primitives. This proves closedness,
additivity on classes and independence of representatives. Original pair pullbacks and
forgetting support commute with the cochain and cocycle constructions.
-/

public section
open CategoryTheory AlgebraicTopology
noncomputable section
namespace Smoothability
variable (P : TopPair.{0})
local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "C" => P.singularCochainComplex R (ZMod 2) R
local notation "V" => relativeModTwoCochainValues P

@[expose] def relativeModTwoSquareCochain (a : (C).X 4) : (C).X 6 :=
  relativeModTwoFaceCochain P cupFace2_4_4 a a

theorem relativeModTwoSquareCochain_values (a : (C).X 4) :
    V 6 (relativeModTwoSquareCochain P a) = modTwoSquareFourValue (V 4 a) :=
  relativeModTwoFaceCochain_values P cupFace2_4_4 a a

theorem relativeModTwoSquareCochain_closed (a : (C).X 4) (ha : (C).d 4 5 a = 0) :
    (C).d 6 7 (relativeModTwoSquareCochain P a) = 0 := by
  apply relativeModTwoCochainValues_injective P 7
  rw [relativeModTwoCochainValues_d, relativeModTwoSquareCochain_values, map_zero]
  apply modTwoSquareFourValue_closed
  rw [← relativeModTwoCochainValues_d, ha, map_zero]

@[expose] def relativeModTwoSquareCocycle (a : (C).cycles 4) : (C).cycles 6 :=
  (C).moduleCatCyclesMk (relativeModTwoSquareCochain P ((C).iCycles 4 a)) 7 (by simp)
    (relativeModTwoSquareCochain_closed P _ (by
      rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
      rfl))
theorem relativeModTwoSquareCocycle_iCycles (a : (C).cycles 4) :
    (C).iCycles 6 (relativeModTwoSquareCocycle P a) =
      relativeModTwoSquareCochain P ((C).iCycles 4 a) :=
  (C).iCycles_moduleCatCyclesMk _ _ _ _ _

theorem relativeModTwoSquareCocycle_class_add (a b : (C).cycles 4) :
    (C).homologyπ 6 (relativeModTwoSquareCocycle P (a + b)) =
      (C).homologyπ 6 (relativeModTwoSquareCocycle P a) +
      (C).homologyπ 6 (relativeModTwoSquareCocycle P b) := by
  rw [← map_add]
  apply (C).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d
    (relativeModTwoFaceCochain P cupFace3_4_4 ((C).iCycles 4 a) ((C).iCycles 4 b))
  apply relativeModTwoCochainValues_injective P 6
  simp only [map_sub, map_add, relativeModTwoSquareCocycle_iCycles,
    relativeModTwoSquareCochain_values, relativeModTwoCochainValues_d,
    relativeModTwoFaceCochain_values]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (modTwoValueDifferential _)]
  apply modTwoSquareFourValue_add_boundary
  · rw [← relativeModTwoCochainValues_d, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    exact (V 5).map_zero
  · rw [← relativeModTwoCochainValues_d, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    exact (V 5).map_zero

/-- Changing a relative cochain by a boundary has the original explicit relative primitive. -/
theorem relativeModTwoSquareCochain_change (a : (C).X 4) (ha : (C).d 4 5 a = 0)
    (c : (C).X 3) :
    relativeModTwoSquareCochain P (a + (C).d 3 4 c) =
      relativeModTwoSquareCochain P a + (C).d 5 6
        (relativeModTwoFaceCochain P cupFace2_3_4 c ((C).d 3 4 c) +
          relativeModTwoFaceCochain P cupFace1_3_3 c c +
          relativeModTwoFaceCochain P cupFace3_4_4 a ((C).d 3 4 c)) := by
  apply relativeModTwoCochainValues_injective P 6
  simp only [map_add, relativeModTwoSquareCochain_values, relativeModTwoCochainValues_d,
    relativeModTwoFaceCochain_values]
  have hva : modTwoValueDifferential (V 4 a) = 0 := by
    rw [← relativeModTwoCochainValues_d, ha, map_zero]
  simpa only [modTwoValueDifferential_add] using
    modTwoSquareFourValue_change (K := TopCat.toSSet.obj P.fst) (V 4 a) hva (V 3 c)

/-- Equal original relative classes have equal square classes, by an actual relative primitive. -/
theorem relativeModTwoSquareCocycle_class_eq (a b : (C).cycles 4)
    (hab : (C).homologyπ 4 a = (C).homologyπ 4 b) :
    (C).homologyπ 6 (relativeModTwoSquareCocycle P a) =
      (C).homologyπ 6 (relativeModTwoSquareCocycle P b) := by
  have hz : (C).homologyπ 4 (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨c, hc⟩ := ((C).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ 3) (a - b)).mp hz
  have hd : (C).iCycles 4 a = (C).iCycles 4 b + (C).d 3 4 c := by
    have he := congrArg ((C).iCycles 4) hc
    have hs : (C).iCycles 4 a - (C).iCycles 4 b = (C).d 3 4 c := by
      simpa only [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i] using he.symm
    exact (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)
  apply (C).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d
    (relativeModTwoFaceCochain P cupFace2_3_4 c ((C).d 3 4 c) +
      relativeModTwoFaceCochain P cupFace1_3_3 c c +
      relativeModTwoFaceCochain P cupFace3_4_4 ((C).iCycles 4 b) ((C).d 3 4 c))
  rw [relativeModTwoSquareCocycle_iCycles, relativeModTwoSquareCocycle_iCycles, hd]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm ((C).d 5 6 _)]
  apply relativeModTwoSquareCochain_change
  rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  rfl

theorem relativeModTwoSquareCochain_natural {Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (Q.singularCochainComplex R (ZMod 2) R).X 4) :
    (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f 6
      (relativeModTwoSquareCochain Q a) =
    relativeModTwoSquareCochain P
      ((TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f 4 a) :=
  relativeModTwoFaceCochain_natural P f cupFace2_4_4 a a

theorem relativeModTwoSquareCocycle_natural {Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (Q.singularCochainComplex R (ZMod 2) R).cycles 4) :
    HomologicalComplex.cyclesMap
      (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f) 6
      (relativeModTwoSquareCocycle Q a) =
      relativeModTwoSquareCocycle P (HomologicalComplex.cyclesMap
        (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f) 4 a) := by
  apply (C).moduleCat_iCycles_injective 6
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
    relativeModTwoSquareCocycle_iCycles, relativeModTwoSquareCocycle_iCycles,
    relativeModTwoSquareCochain_natural]
  exact congrArg (relativeModTwoSquareCochain P) (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i
      (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f) 4) a).symm

theorem relativeModTwoSquareCochain_forget (a : (C).X 4) :
    (P.singularCochainComplexShortComplex R (ZMod 2) R).f.f 6
      (relativeModTwoSquareCochain P a) =
    modTwoSimplicialSquareCochain (TopCat.toSSet.obj P.fst)
      ((P.singularCochainComplexShortComplex R (ZMod 2) R).f.f 4 a) := by
  apply (modTwoSimplicialCochainValuesEquiv (TopCat.toSSet.obj P.fst) 6).injective
  rw [modTwoSimplicialSquareCochain_values]
  exact relativeModTwoSquareCochain_values P a

theorem relativeModTwoSquareCocycle_forget (a : (C).cycles 4) :
    HomologicalComplex.cyclesMap (P.singularCochainComplexShortComplex R (ZMod 2) R).f 6
      (relativeModTwoSquareCocycle P a) =
    modTwoSimplicialSquareCocycle (TopCat.toSSet.obj P.fst)
      (HomologicalComplex.cyclesMap (P.singularCochainComplexShortComplex R (ZMod 2) R).f 4 a) := by
  apply (modTwoSimplicialCochains (TopCat.toSSet.obj P.fst)).moduleCat_iCycles_injective 6
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
    relativeModTwoSquareCocycle_iCycles, modTwoSimplicialSquareCocycle_iCycles,
    relativeModTwoSquareCochain_forget]
  exact congrArg (modTwoSimplicialSquareCochain (TopCat.toSSet.obj P.fst))
    (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (P.singularCochainComplexShortComplex R (ZMod 2) R).f 4) a).symm
end Smoothability
