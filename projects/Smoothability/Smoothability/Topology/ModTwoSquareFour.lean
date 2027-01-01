/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoSquareFourCochain
public import Smoothability.Topology.ModuleCohomology
public import Mathlib.Algebra.Module.ZMod
/-! # The natural degree-four Steenrod square on original cohomology

The actual cup-two square descends to a linear map from degree four to degree six.
The representative theorem keeps the original cocycle formula visible, and naturality
uses the original cohomology pullback. The relative extension and Cartan identity are
separate results; neither is assumed in this construction.
-/

public section
open CategoryTheory
noncomputable section
namespace Smoothability
variable (K : SSet.{0})
local notation "C" => modTwoSimplicialCochains K
private def squareFourClassFun (a : (C).homology 4) : (C).homology 6 :=
  (C).homologyπ 6 (modTwoSimplicialSquareCocycle K
    (Classical.choose ((C).moduleCat_homologyπ_surjective 4 a)))
private theorem squareFourClassFun_homologyπ (a : (C).cycles 4) :
    squareFourClassFun K ((C).homologyπ 4 a) =
      (C).homologyπ 6 (modTwoSimplicialSquareCocycle K a) :=
  modTwoSimplicialSquareCocycle_class_eq K _ _
    (Classical.choose_spec ((C).moduleCat_homologyπ_surjective 4 ((C).homologyπ 4 a)))
private theorem squareFourClassFun_add (a b : (C).homology 4) :
    squareFourClassFun K (a + b) = squareFourClassFun K a + squareFourClassFun K b := by
  obtain ⟨a, rfl⟩ := (C).moduleCat_homologyπ_surjective 4 a
  obtain ⟨b, rfl⟩ := (C).moduleCat_homologyπ_surjective 4 b
  rw [← map_add, squareFourClassFun_homologyπ, squareFourClassFun_homologyπ,
    squareFourClassFun_homologyπ, modTwoSimplicialSquareCocycle_class_add]

def modTwoSimplicialSqTwoFour : (C).homology 4 →ₗ[ZMod 2] (C).homology 6 :=
  (AddMonoidHom.mk' (squareFourClassFun K) (squareFourClassFun_add K)).toZModLinearMap 2

theorem modTwoSimplicialSqTwoFour_homologyπ (a : (C).cycles 4) :
    modTwoSimplicialSqTwoFour K ((C).homologyπ 4 a) =
      (C).homologyπ 6 (modTwoSimplicialSquareCocycle K a) :=
  squareFourClassFun_homologyπ K a

theorem modTwoSimplicialSqTwoFour_natural {L : SSet.{0}} (f : K ⟶ L)
    (a : (modTwoSimplicialCochains L).homology 4) :
    modTwoSimplicialSqTwoFour K
      (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
          (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f) 4 a) =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
          (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f) 6
        (modTwoSimplicialSqTwoFour L a) := by
  obtain ⟨a, rfl⟩ := (modTwoSimplicialCochains L).moduleCat_homologyπ_surjective 4 a
  rw [modTwoSimplicialSqTwoFour_homologyπ]
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply,
    modTwoSimplicialSqTwoFour_homologyπ, ← modTwoSimplicialSquareCocycle_natural]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (SSet.cochainComplexMap (R := ModuleCat.of (ZMod 2) (ZMod 2))
      (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) f) 6)
      (modTwoSimplicialSquareCocycle L a)).symm

variable (X : Type) [TopologicalSpace X]
@[expose] def singularSqTwoFour :
    singularModuleCohomology (ZMod 2) 4 X →ₗ[ZMod 2]
      singularModuleCohomology (ZMod 2) 6 X :=
  modTwoSimplicialSqTwoFour (TopCat.toSSet.obj (TopCat.of X))

theorem singularSqTwoFour_homologyπ
    (a : ((TopCat.of X).singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2))
      (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))).cycles 4) :
    singularSqTwoFour X
      (((TopCat.of X).singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2))
        (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))).homologyπ 4 a) =
      ((TopCat.of X).singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2))
        (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))).homologyπ 6
        (modTwoSimplicialSquareCocycle (TopCat.toSSet.obj (TopCat.of X)) a) :=
  modTwoSimplicialSqTwoFour_homologyπ _ a

variable {X} in
theorem singularSqTwoFour_natural {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (a : singularModuleCohomology (ZMod 2) 4 Y) :
    singularSqTwoFour X (singularModuleCohomologyMap (ZMod 2) 4 f a) =
      singularModuleCohomologyMap (ZMod 2) 6 f (singularSqTwoFour Y a) :=
  modTwoSimplicialSqTwoFour_natural (TopCat.toSSet.obj (TopCat.of X))
    (TopCat.toSSet.map (TopCat.ofHom f)) a
end Smoothability
