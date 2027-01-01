/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexLocalDegree
public import Smoothability.Topology.IntegralFirstCohomology
public import Smoothability.Topology.ModuleCohomologyHomotopy
public import TauCeti.AlgebraicTopology.Cohomology.Local

/-! # The integral local Thom class in the complex plane

The class is the actual connecting image of positive winding on the punctured plane.
Its normalization is therefore compatible with the original radial map and circle loop.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti
open scoped ContinuousMap

namespace Smoothability

local instance complexLocalCohomologyLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear

local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- Positive winding on the punctured complex plane, pulled back by radial projection. -/
@[expose] def puncturedComplexWindingClass :
    singularModuleCohomology ℤ 1 ({0}ᶜ : Set ℂ) :=
  singularModuleCohomologyMap ℤ 1 puncturedComplexCircleHomotopyEquiv.toFun
    circleWindingCohomologyClass

/-- The actual relative connecting map is an isomorphism in local degree two. -/
theorem isIso_complexLocalCohomologyConnecting :
    IsIso ((Pℂ).singularCohomologyδ Rℤ ℤ Rℤ 1 2) := by
  exact ((Pℂ).shortExact_singularCochainComplexShortComplex Rℤ ℤ Rℤ).isIso_δ 1 2
    (by simp) (isZero_singularModuleCohomology_contractible ℤ 1 (X := ℂ) (by decide))
    (isZero_singularModuleCohomology_contractible ℤ 2 (X := ℂ) (by decide))

/-- The local cohomology equivalence is the original connecting homomorphism. -/
@[expose] def complexLocalCohomologyConnectingEquiv :
    singularModuleCohomology ℤ 1 ({0}ᶜ : Set ℂ) ≃ₗ[ℤ]
      (Pℂ).singularCohomology Rℤ ℤ Rℤ 2 :=
  have := isIso_complexLocalCohomologyConnecting
  (asIso ((Pℂ).singularCohomologyδ Rℤ ℤ Rℤ 1 2)).toLinearEquiv

/-- The connecting equivalence computes by the displayed original connecting map. -/
@[simp]
theorem complexLocalCohomologyConnectingEquiv_apply
    (a : singularModuleCohomology ℤ 1 ({0}ᶜ : Set ℂ)) :
    complexLocalCohomologyConnectingEquiv a =
      ((Pℂ).singularCohomologyδ Rℤ ℤ Rℤ 1 2) a := rfl

/-- The integral Thom class of the complex plane is the connecting image of positive winding. -/
@[expose] def complexLocalThomClass : (Pℂ).singularCohomology Rℤ ℤ Rℤ 2 :=
  complexLocalCohomologyConnectingEquiv puncturedComplexWindingClass

/-- A normalized integer coordinate on the actual local integral cohomology group. -/
@[expose] def complexLocalCohomologyEquiv :
    (Pℂ).singularCohomology Rℤ ℤ Rℤ 2 ≃ₗ[ℤ] ℤ :=
  complexLocalCohomologyConnectingEquiv.symm.trans
    ((singularModuleCohomologyHomotopyEquiv ℤ 1 puncturedComplexCircleHomotopyEquiv).symm.trans
      circleFirstCohomologyEquiv)

/-- The connecting image of winding is the positive generator in the normalized coordinate. -/
@[simp]
theorem complexLocalCohomologyEquiv_thom :
    complexLocalCohomologyEquiv complexLocalThomClass = 1 := by
  change circleFirstCohomologyEquiv
    ((singularModuleCohomologyHomotopyEquiv ℤ 1 puncturedComplexCircleHomotopyEquiv).symm
      (complexLocalCohomologyConnectingEquiv.symm
        (complexLocalCohomologyConnectingEquiv puncturedComplexWindingClass))) = 1
  rw [LinearEquiv.symm_apply_apply]
  change circleFirstCohomologyEquiv
    ((singularModuleCohomologyHomotopyEquiv ℤ 1 puncturedComplexCircleHomotopyEquiv).symm
      (singularModuleCohomologyHomotopyEquiv ℤ 1 puncturedComplexCircleHomotopyEquiv
        circleWindingCohomologyClass)) = 1
  rw [LinearEquiv.symm_apply_apply, circleFirstCohomologyEquiv_winding]

/-- The displayed Thom class generates the original local integral cohomology group. -/
theorem span_complexLocalThomClass : Submodule.span ℤ {complexLocalThomClass} = ⊤ := by
  refine (Submodule.span_singleton_eq_top_iff ℤ _).mpr fun a =>
    ⟨complexLocalCohomologyEquiv a, complexLocalCohomologyEquiv.injective ?_⟩
  calc
    _ = complexLocalCohomologyEquiv a • complexLocalCohomologyEquiv _ :=
      complexLocalCohomologyEquiv.map_smul' _ _
    _ = _ := by rw [complexLocalCohomologyEquiv_thom]; exact mul_one _

/-- The action on local cohomology is the actual winding degree, for every class. -/
theorem complexLocalCohomologyMap_eq_winding (f : Pℂ ⟶ Pℂ)
    (a : (Pℂ).singularCohomology Rℤ ℤ Rℤ 2) :
    TopPair.singularCohomologyMap f 2 a =
      Circle.degree (Circle.expLoop.map (complexLocalBoundaryMap f).continuous) • a := by
  apply (singularCohomologyComplSingletonKroneckerEquiv Rℤ Rℤ
    (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ (0 : ℂ)) 2).injective
  erw [singularCohomologyComplSingletonKroneckerEquiv_apply,
    singularCohomologyComplSingletonKroneckerEquiv_apply]
  ext u
  change relativeModuleEvaluation ℤ Pℂ 2 (TopPair.singularCohomologyMap f 2 a) u =
    relativeModuleEvaluation ℤ Pℂ 2
      (Circle.degree (Circle.expLoop.map (complexLocalBoundaryMap f).continuous) • a) u
  rw [relativeModuleEvaluation_natural, complexLocalHomologyMap_eq_winding,
    map_zsmul, map_zsmul, LinearMap.smul_apply]

end Smoothability
