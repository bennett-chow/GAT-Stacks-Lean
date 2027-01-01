/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionEulerClass
public import Smoothability.Kummer.ExceptionalPairing
public import Smoothability.Kummer.ResolutionBallRetraction

/-! # Thom and Euler classes on the original bounded exceptional piece -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.Kummer

local instance resolutionBallThomLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- Inclusion of the actual bounded resolution pair into the full exceptional Thom pair. -/
@[expose] def resolutionBallThomPairInclusion : resolutionLocalPair ⟶ resolutionThomPair :=
  TopPair.ofSubsetMap (B := (resolutionBallRegular : Set resolutionBall))
    (B' := resolutionThomComplement)
    (TopCat.ofHom (ContinuousMap.subtypeVal (resolutionBall : Set Resolution))) fun _ h => h

/-- The integral Thom class on the actual bounded piece used in the global Kummer gluing. -/
@[expose] def resolutionBallThomClass : resolutionLocalPair.singularCohomology Rℤ ℤ Rℤ 2 :=
  TopPair.singularCohomologyMap resolutionBallThomPairInclusion 2 resolutionThomClass

/-- The original base projection restricted to the actual bounded piece. -/
@[expose] def resolutionBallBase : C(resolutionBall, ProjectiveLine) :=
  resolutionBase.comp (ContinuousMap.subtypeVal (resolutionBall : Set Resolution))

/-- The bounded-piece homotopy equivalence uses the original base projection. -/
theorem resolutionBallProjectiveHomotopyEquiv_apply (x : resolutionBall) :
    resolutionBallProjectiveHomotopyEquiv x = resolutionBallBase x :=
  resolutionBase_scale 0 x.1

/-- Pullback by the original bounded-piece projection is an integral cohomology equivalence. -/
@[expose] def resolutionBallBaseCohomologyEquiv :
    singularModuleCohomology ℤ 2 ProjectiveLine ≃ₗ[ℤ]
      singularModuleCohomology ℤ 2 resolutionBall :=
  singularModuleCohomologyHomotopyEquiv ℤ 2 resolutionBallProjectiveHomotopyEquiv

/-- The bounded-piece cohomology equivalence computes by its original base projection. -/
@[simp]
theorem resolutionBallBaseCohomologyEquiv_apply
    (a : singularModuleCohomology ℤ 2 ProjectiveLine) :
    resolutionBallBaseCohomologyEquiv a = singularModuleCohomologyMap ℤ 2 resolutionBallBase a := by
  have h : resolutionBallProjectiveHomotopyEquiv.toFun = resolutionBallBase := by
    ext x
    exact resolutionBallProjectiveHomotopyEquiv_apply x
  rw [resolutionBallBaseCohomologyEquiv, singularModuleCohomologyHomotopyEquiv_apply, h]

/-- The original integral base class on the bounded exceptional piece. -/
@[expose] def resolutionBallCohomologyGenerator : singularModuleCohomology ℤ 2 resolutionBall :=
  resolutionBallBaseCohomologyEquiv projectiveLineCohomologyGenerator

/-- The integral coordinate on the actual bounded piece uses the normalized
projective-line class. -/
@[expose] def resolutionBallCohomologyEquiv : singularModuleCohomology ℤ 2 resolutionBall ≃ₗ[ℤ] ℤ :=
  resolutionBallBaseCohomologyEquiv.symm.trans projectiveLineCohomologyEquiv

/-- The original base class has coordinate one on the bounded piece. -/
@[simp]
theorem resolutionBallCohomologyEquiv_generator :
    resolutionBallCohomologyEquiv resolutionBallCohomologyGenerator = 1 := by
  change projectiveLineCohomologyEquiv
    (resolutionBallBaseCohomologyEquiv.symm
      (resolutionBallBaseCohomologyEquiv projectiveLineCohomologyGenerator)) = 1
  rw [LinearEquiv.symm_apply_apply, projectiveLineCohomologyEquiv_generator]

/-- The original base class generates the entire integral second cohomology of the bounded piece. -/
theorem span_resolutionBallCohomologyGenerator :
    Submodule.span ℤ {resolutionBallCohomologyGenerator} = ⊤ := by
  refine (Submodule.span_singleton_eq_top_iff ℤ _).mpr fun a =>
    ⟨resolutionBallCohomologyEquiv a, resolutionBallCohomologyEquiv.injective ?_⟩
  calc
    _ = resolutionBallCohomologyEquiv a • resolutionBallCohomologyEquiv _ :=
      resolutionBallCohomologyEquiv.map_smul' _ _
    _ = _ := by rw [resolutionBallCohomologyEquiv_generator]; exact mul_one _

/-- On the original bounded pair, the actual Thom image is minus twice the
integral base generator. -/
theorem resolutionBallThomClass_absolute :
    (resolutionLocalPair.singularCohomologyπ Rℤ ℤ Rℤ 2) resolutionBallThomClass =
      (-2 : ℤ) • resolutionBallCohomologyGenerator := by
  have h := ConcreteCategory.congr_hom
    (resolutionLocalPair.singularCohomologyπ_naturality
      (R := Rℤ) (k := ℤ) (M := Rℤ) resolutionBallThomPairInclusion 2) resolutionThomClass
  have hf : TopPair.Hom.fst resolutionBallThomPairInclusion =
      TopCat.ofHom (ContinuousMap.subtypeVal (resolutionBall : Set Resolution)) :=
    TopPair.ofSubsetMap_fst _ _
  rw [hf] at h
  change singularModuleCohomologyMap ℤ 2
    (ContinuousMap.subtypeVal (resolutionBall : Set Resolution))
    resolutionThomAbsoluteClass =
      (resolutionLocalPair.singularCohomologyπ Rℤ ℤ Rℤ 2) resolutionBallThomClass at h
  rw [← h, resolutionThomAbsoluteClass_eq, map_zsmul, ← LinearMap.comp_apply,
    ← singularModuleCohomologyMap_comp]
  change (-2 : ℤ) • singularModuleCohomologyMap ℤ 2 resolutionBallBase
    projectiveLineCohomologyGenerator = _
  rw [← resolutionBallBaseCohomologyEquiv_apply]
  rfl

end Smoothability.Kummer
