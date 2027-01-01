/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexLocalCohomology

/-! # Relative winding and extension across a zero section

Multiplying a fibre direction by the square of a direction that extends across the whole pair
preserves the relative Thom class. This is the transition law needed for the exceptional bundle.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance relativeWindingLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear

local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- Naturality expresses the actual pullback of the local Thom class as relative winding. -/
theorem complexLocalThomClass_pullback (P : TopPair) (f : P ⟶ Pℂ) :
    TopPair.singularCohomologyMap f 2 complexLocalThomClass =
      (P.singularCohomologyδ Rℤ ℤ Rℤ 1 2)
        (singularModuleCohomologyMap ℤ 1
          (puncturedComplexCircleHomotopyEquiv.toFun.comp (TopPair.Hom.snd f).hom)
          circleWindingCohomologyClass) := by
  change TopPair.singularCohomologyMap f 2
    (((Pℂ).singularCohomologyδ Rℤ ℤ Rℤ 1 2) puncturedComplexWindingClass) = _
  erw [singularModuleCohomologyMap_comp, LinearMap.comp_apply]
  exact ConcreteCategory.congr_hom
    (P.singularCohomologyδ_naturality (R := Rℤ) (k := ℤ) (M := Rℤ) f 1 2)
    puncturedComplexWindingClass

/-- A circle direction that extends across the ambient space has zero relative winding. -/
theorem relativeWinding_eq_zero_of_extension (P : TopPair) (b : C(P.fst, Circle)) :
    (P.singularCohomologyδ Rℤ ℤ Rℤ 1 2)
      (singularModuleCohomologyMap ℤ 1 (b.comp P.map.hom) circleWindingCohomologyClass) = 0 := by
  erw [singularModuleCohomologyMap_comp, LinearMap.comp_apply]
  exact ConcreteCategory.congr_hom
    (P.singularCohomologyMap_comp_singularCohomologyδ Rℤ ℤ Rℤ 1 2)
    (singularModuleCohomologyMap ℤ 1 b circleWindingCohomologyClass)

/-- Adding twice an extendible winding leaves the relative connecting image unchanged. -/
theorem relativeWinding_square_extension (P : TopPair) [PathConnectedSpace P.snd]
    (f : C(P.snd, Circle)) (b : C(P.fst, Circle)) :
    (P.singularCohomologyδ Rℤ ℤ Rℤ 1 2)
        (singularModuleCohomologyMap ℤ 1 (f * (b.comp P.map.hom) ^ 2)
          circleWindingCohomologyClass) =
      (P.singularCohomologyδ Rℤ ℤ Rℤ 1 2)
        (singularModuleCohomologyMap ℤ 1 f circleWindingCohomologyClass) := by
  rw [circleWindingCohomologyClass_mul, circleWindingCohomologyClass_sq, map_add, map_zsmul,
    relativeWinding_eq_zero_of_extension, zsmul_zero, add_zero]

/-- A squared ambient direction does not change a fibre's actual relative Thom class. -/
theorem complexLocalThomClass_pullback_eq_of_square (P : TopPair) [PathConnectedSpace P.snd]
    (f g : P ⟶ Pℂ) (b : C(P.fst, Circle))
    (h : puncturedComplexCircleHomotopyEquiv.toFun.comp (TopPair.Hom.snd f).hom =
      (puncturedComplexCircleHomotopyEquiv.toFun.comp (TopPair.Hom.snd g).hom) *
        (b.comp P.map.hom) ^ 2) :
    TopPair.singularCohomologyMap f 2 complexLocalThomClass =
      TopPair.singularCohomologyMap g 2 complexLocalThomClass := by
  rw [complexLocalThomClass_pullback, complexLocalThomClass_pullback, h]
  exact relativeWinding_square_extension P _ b

end Smoothability
