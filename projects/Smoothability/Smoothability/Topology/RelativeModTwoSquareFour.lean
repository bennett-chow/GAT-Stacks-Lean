/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeModTwoSquareCochain
public import Smoothability.Topology.ModTwoSquareFour
/-! # The natural degree-four square on original relative singular cohomology. -/
public section
open CategoryTheory AlgebraicTopology
noncomputable section
namespace Smoothability
variable (P : TopPair.{0})
local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "C" => P.singularCochainComplex R (ZMod 2) R
private def relativeSquareFourClassFun (a : (C).homology 4) : (C).homology 6 :=
  (C).homologyπ 6 (relativeModTwoSquareCocycle P
    (Classical.choose ((C).moduleCat_homologyπ_surjective 4 a)))
private theorem relativeSquareFourClassFun_homologyπ (a : (C).cycles 4) :
    relativeSquareFourClassFun P ((C).homologyπ 4 a) =
      (C).homologyπ 6 (relativeModTwoSquareCocycle P a) :=
  relativeModTwoSquareCocycle_class_eq P _ _
    (Classical.choose_spec ((C).moduleCat_homologyπ_surjective 4 ((C).homologyπ 4 a)))
private theorem relativeSquareFourClassFun_add (a b : (C).homology 4) :
    relativeSquareFourClassFun P (a + b) =
      relativeSquareFourClassFun P a + relativeSquareFourClassFun P b := by
  obtain ⟨a, rfl⟩ := (C).moduleCat_homologyπ_surjective 4 a
  obtain ⟨b, rfl⟩ := (C).moduleCat_homologyπ_surjective 4 b
  rw [← map_add, relativeSquareFourClassFun_homologyπ, relativeSquareFourClassFun_homologyπ,
    relativeSquareFourClassFun_homologyπ, relativeModTwoSquareCocycle_class_add]

def relativeSqTwoFour :
    P.singularCohomology R (ZMod 2) R 4 →ₗ[ZMod 2] P.singularCohomology R (ZMod 2) R 6 :=
  (AddMonoidHom.mk' (relativeSquareFourClassFun P)
    (relativeSquareFourClassFun_add P)).toZModLinearMap 2

theorem relativeSqTwoFour_homologyπ (a : (C).cycles 4) :
    relativeSqTwoFour P ((C).homologyπ 4 a) =
      (C).homologyπ 6 (relativeModTwoSquareCocycle P a) :=
  relativeSquareFourClassFun_homologyπ P a

theorem relativeSqTwoFour_natural {Q : TopPair.{0}} (f : P ⟶ Q)
    (a : Q.singularCohomology R (ZMod 2) R 4) :
    relativeSqTwoFour P
      (TopPair.singularCohomologyMap («R» := R) (k := ZMod 2) (M := R) f 4 a) =
      TopPair.singularCohomologyMap («R» := R) (k := ZMod 2) (M := R) f 6
        (relativeSqTwoFour Q a) := by
  obtain ⟨a, rfl⟩ := (Q.singularCochainComplex R (ZMod 2) R).moduleCat_homologyπ_surjective 4 a
  rw [relativeSqTwoFour_homologyπ]
  change relativeSqTwoFour P (HomologicalComplex.homologyMap
      (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f) 4
      ((Q.singularCochainComplex R (ZMod 2) R).homologyπ 4 a)) = _
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply,
    relativeSqTwoFour_homologyπ, ← relativeModTwoSquareCocycle_natural]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f) 6)
      (relativeModTwoSquareCocycle Q a)).symm

theorem relativeSqTwoFour_forget (a : P.singularCohomology R (ZMod 2) R 4) :
    P.singularCohomologyπ R (ZMod 2) R 6 (relativeSqTwoFour P a) =
      singularSqTwoFour P.fst (P.singularCohomologyπ R (ZMod 2) R 4 a) := by
  obtain ⟨a, rfl⟩ := (C).moduleCat_homologyπ_surjective 4 a
  rw [relativeSqTwoFour_homologyπ]
  change HomologicalComplex.homologyMap
      (P.singularCochainComplexShortComplex R (ZMod 2) R).f 6
      ((C).homologyπ 6 (relativeModTwoSquareCocycle P a)) =
    modTwoSimplicialSqTwoFour (TopCat.toSSet.obj P.fst)
      (HomologicalComplex.homologyMap
        (P.singularCochainComplexShortComplex R (ZMod 2) R).f 4 ((C).homologyπ 4 a))
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply,
    relativeModTwoSquareCocycle_forget]
  have he := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (P.singularCochainComplexShortComplex R (ZMod 2) R).f 4) a
  simp only [ModuleCat.comp_apply] at he
  rw [he]
  exact (modTwoSimplicialSqTwoFour_homologyπ _ _).symm
end Smoothability
