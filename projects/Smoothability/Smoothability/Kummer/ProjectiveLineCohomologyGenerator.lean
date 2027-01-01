/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ProjectiveLinePuncture
public import Smoothability.Topology.ComplexLocalCohomology
public import Smoothability.Topology.RelativeCohomologyExcision
public import Smoothability.Topology.RelativeIntersection

/-! # The integral projective-line generator normalized in the original right affine chart -/

public section
noncomputable section

open CategoryTheory Topology

namespace Smoothability.Kummer

local instance projectiveLineGeneratorLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The projective line relative to the complement of the right-chart origin. -/
abbrev projectiveLinePointPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of ProjectiveLine) ({projectiveLineRight 0}ᶜ : Set ProjectiveLine)

/-- The original right affine chart as a map of local pairs at zero. -/
@[expose] def projectiveLineRightLocalPairMap : Pℂ ⟶ projectiveLinePointPair :=
  TopPair.ofSubsetMap (TopCat.ofHom projectiveLineRight)
    fun _ hx h => hx (projectiveLineRight_injective h)

/-- The local chart pair agrees with the actual restriction to its open image. -/
@[expose] def projectiveLineRightLocalPairIso : Pℂ ≅
    TopPair.interPair (X := TopCat.of ProjectiveLine) (Set.range projectiveLineRight)
      ({projectiveLineRight 0}ᶜ : Set ProjectiveLine) :=
  TopPair.ofSubsetIso isOpenEmbedding_projectiveLineRight.isEmbedding.toHomeomorph (by
    intro z
    change z ≠ 0 ↔ projectiveLineRight z ≠ projectiveLineRight 0
    exact not_congr projectiveLineRight_injective.eq_iff.symm)

/-- The image identification preserves the original right affine local map. -/
theorem projectiveLineRightLocalPairIso_comp : projectiveLineRightLocalPairIso.hom ≫
    TopPair.excisionMap (X := TopCat.of ProjectiveLine) (Set.range projectiveLineRight)
      ({projectiveLineRight 0}ᶜ : Set ProjectiveLine) = projectiveLineRightLocalPairMap := by
  apply TopPair.hom_ext_of_fst
  ext z
  change TopPair.Hom.fst (TopPair.excisionMap _ _)
    (TopPair.Hom.fst projectiveLineRightLocalPairIso.hom z) = _
  erw [TopPair.excisionMap_fst_apply, projectiveLineRightLocalPairIso,
    TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  erw [projectiveLineRightLocalPairMap, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- Excision makes pullback by the actual right affine local map an isomorphism in every degree. -/
instance projectiveLineRightLocalPairMap_cohomology_isIso (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ)
      projectiveLineRightLocalPairMap n) := by
  have : IsIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ)
      (TopPair.excisionMap (X := TopCat.of ProjectiveLine) (Set.range projectiveLineRight)
        ({projectiveLineRight 0}ᶜ : Set ProjectiveLine)) n) :=
    isIso_relativeCohomologyMap_excision Rℤ Rℤ
      (X := TopCat.of ProjectiveLine) isOpenEmbedding_projectiveLineRight.isOpen_range
      isClosed_singleton (Set.singleton_subset_iff.mpr ⟨0, rfl⟩) n
  erw [← projectiveLineRightLocalPairIso_comp, TopPair.singularCohomologyMap_comp]
  infer_instance

/-- The original local chart gives the degree-two cohomology equivalence by excision. -/
@[expose] def projectiveLineLocalCohomologyEquiv :
    projectiveLinePointPair.singularCohomology Rℤ ℤ Rℤ 2 ≃ₗ[ℤ]
      (Pℂ).singularCohomology Rℤ ℤ Rℤ 2 :=
  (asIso (TopPair.singularCohomologyMap projectiveLineRightLocalPairMap 2)).toLinearEquiv

/-- The local equivalence computes by restriction to the original right affine chart. -/
@[simp]
theorem projectiveLineLocalCohomologyEquiv_apply
    (a : projectiveLinePointPair.singularCohomology Rℤ ℤ Rℤ 2) :
    projectiveLineLocalCohomologyEquiv a =
      TopPair.singularCohomologyMap projectiveLineRightLocalPairMap 2 a := rfl

instance projectiveLinePointPair_cohomologyOne :
    Subsingleton (singularModuleCohomology ℤ 1 projectiveLinePointPair.snd) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleCohomology_contractible ℤ 1
      (X := ({projectiveLineRight 0}ᶜ : Set ProjectiveLine)) (by decide))

instance projectiveLinePointPair_cohomologyTwo :
    Subsingleton (singularModuleCohomology ℤ 2 projectiveLinePointPair.snd) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleCohomology_contractible ℤ 2
      (X := ({projectiveLineRight 0}ᶜ : Set ProjectiveLine)) (by decide))

/-- Actual second integral cohomology of the projective line, normalized in its right chart. -/
@[expose] def projectiveLineCohomologyEquiv : singularModuleCohomology ℤ 2 ProjectiveLine ≃ₗ[ℤ] ℤ :=
  (relativeCohomologyTwoEquiv ℤ projectiveLinePointPair).symm.trans
    (projectiveLineLocalCohomologyEquiv.trans complexLocalCohomologyEquiv)

/-- The positive local complex class extended through the original right affine chart. -/
@[expose] def projectiveLineCohomologyGenerator : singularModuleCohomology ℤ 2 ProjectiveLine :=
  relativeCohomologyTwoEquiv ℤ projectiveLinePointPair
    (projectiveLineLocalCohomologyEquiv.symm complexLocalThomClass)

/-- The generator is normalized by the original positive local winding class. -/
@[simp]
theorem projectiveLineCohomologyEquiv_generator :
    projectiveLineCohomologyEquiv projectiveLineCohomologyGenerator = 1 := by
  change complexLocalCohomologyEquiv (projectiveLineLocalCohomologyEquiv
    ((relativeCohomologyTwoEquiv ℤ projectiveLinePointPair).symm
      ((relativeCohomologyTwoEquiv ℤ projectiveLinePointPair)
        (projectiveLineLocalCohomologyEquiv.symm complexLocalThomClass)))) = 1
  erw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
    complexLocalCohomologyEquiv_thom]

/-- The normalized class generates the entire integral second cohomology of the projective line. -/
theorem span_projectiveLineCohomologyGenerator :
    Submodule.span ℤ {projectiveLineCohomologyGenerator} = ⊤ := by
  refine (Submodule.span_singleton_eq_top_iff ℤ _).mpr fun a =>
    ⟨projectiveLineCohomologyEquiv a, projectiveLineCohomologyEquiv.injective ?_⟩
  calc
    _ = projectiveLineCohomologyEquiv a • projectiveLineCohomologyEquiv _ :=
      projectiveLineCohomologyEquiv.map_smul' _ _
    _ = _ := by rw [projectiveLineCohomologyEquiv_generator]; exact mul_one _

end Smoothability.Kummer
