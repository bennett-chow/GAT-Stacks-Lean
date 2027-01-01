/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionThomFibers
public import Smoothability.Kummer.ProjectiveLineCohomologyGenerator
public import Smoothability.Kummer.ResolutionSectionLocalDegree

/-! # The original section pulls the integral Thom class back with multiplicity minus two -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.Kummer

local instance resolutionSectionThomPullbackLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The actual section defines a map of pairs with support at its unique zero. -/
@[expose] def resolutionSectionPairMap : projectiveLinePointPair ⟶ resolutionThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom resolutionSection)
    fun p hp h => hp ((resolutionSection_zero_iff p).mp h)

/-- The original section in the right affine chart, with its actual fibre expression. -/
@[expose] def resolutionSectionRightChartPairMap : Pℂ ⟶ resolutionChartThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun t => (resolutionSectionRightFiber t, t),
      continuous_resolutionSectionRightFiber.prodMk continuous_id⟩)
    fun t ht h => ht ((resolutionSectionRightFiber_eq_zero t).mp h)

/-- The section's original local chart and global pair maps form the actual commuting square. -/
theorem resolutionSectionPairMap_right :
    projectiveLineRightLocalPairMap ≫ resolutionSectionPairMap =
      resolutionSectionRightChartPairMap ≫ resolutionRightThomPairMap := by
  apply TopPair.hom_ext_of_fst
  ext t
  change TopPair.Hom.fst resolutionSectionPairMap
    (TopPair.Hom.fst projectiveLineRightLocalPairMap t) =
      TopPair.Hom.fst resolutionRightThomPairMap
        (TopPair.Hom.fst resolutionSectionRightChartPairMap t)
  erw [resolutionSectionPairMap, TopPair.ofSubsetMap_fst_apply,
    projectiveLineRightLocalPairMap, TopPair.ofSubsetMap_fst_apply,
    resolutionRightThomPairMap, TopPair.ofSubsetMap_fst_apply,
    resolutionSectionRightChartPairMap, TopPair.ofSubsetMap_fst_apply]
  exact resolutionSection_right t

/-- Projecting the local section to its fibre gives the original local degree-minus-two map. -/
theorem resolutionSectionRightChartPairMap_fiber :
    resolutionSectionRightChartPairMap ≫ resolutionChartFiberPairMap =
      resolutionSectionLocalPairMap := by
  apply TopPair.hom_ext_of_fst
  ext t
  change TopPair.Hom.fst resolutionChartFiberPairMap
    (TopPair.Hom.fst resolutionSectionRightChartPairMap t) = _
  erw [resolutionChartFiberPairMap, TopPair.ofSubsetMap_fst_apply,
    resolutionSectionRightChartPairMap, TopPair.ofSubsetMap_fst_apply,
    resolutionSectionLocalPairMap, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The original section fibre expression acts as minus twice identity on local cohomology. -/
theorem resolutionSectionLocalPairMap_cohomology
    (a : (Pℂ).singularCohomology Rℤ ℤ Rℤ 2) :
    TopPair.singularCohomologyMap resolutionSectionLocalPairMap 2 a = (-2 : ℤ) • a := by
  rw [complexLocalCohomologyMap_eq_winding, resolutionSectionLocalPairMap_boundary,
    resolutionSectionBoundaryDirection_degree, Circle.degree_expLoop, mul_one]

/-- The global section's Thom pullback restricts to minus twice the normalized local generator. -/
theorem resolutionSectionThomPullback_local :
    TopPair.singularCohomologyMap projectiveLineRightLocalPairMap 2
        (TopPair.singularCohomologyMap resolutionSectionPairMap 2 resolutionThomClass) =
      (-2 : ℤ) • complexLocalThomClass := by
  erw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    resolutionSectionPairMap_right, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, resolutionThomClass_right,
    ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    resolutionSectionRightChartPairMap_fiber, resolutionSectionLocalPairMap_cohomology]

/-- The actual relative section pullback is minus twice the normalized
projective-line local class. -/
theorem resolutionSectionThomPullback_relative :
    TopPair.singularCohomologyMap resolutionSectionPairMap 2 resolutionThomClass =
      (-2 : ℤ) • projectiveLineLocalCohomologyEquiv.symm complexLocalThomClass := by
  apply projectiveLineLocalCohomologyEquiv.injective
  rw [map_zsmul, LinearEquiv.apply_symm_apply, projectiveLineLocalCohomologyEquiv_apply]
  exact resolutionSectionThomPullback_local

/-- The image of the original integral Thom class in absolute cohomology of the resolution. -/
@[expose] def resolutionThomAbsoluteClass : singularModuleCohomology ℤ 2 Resolution :=
  (resolutionThomPair.singularCohomologyπ Rℤ ℤ Rℤ 2) resolutionThomClass

/-- The original section pulls the Thom image back to minus twice the normalized
integral generator. -/
theorem resolutionSectionThomPullback_absolute :
    singularModuleCohomologyMap ℤ 2 resolutionSection resolutionThomAbsoluteClass =
      (-2 : ℤ) • projectiveLineCohomologyGenerator := by
  have h := ConcreteCategory.congr_hom
    (projectiveLinePointPair.singularCohomologyπ_naturality
      (R := Rℤ) (k := ℤ) (M := Rℤ) resolutionSectionPairMap 2) resolutionThomClass
  have hf : TopPair.Hom.fst resolutionSectionPairMap = TopCat.ofHom resolutionSection :=
    TopPair.ofSubsetMap_fst _ _
  rw [hf] at h
  change singularModuleCohomologyMap ℤ 2 resolutionSection resolutionThomAbsoluteClass =
    (projectiveLinePointPair.singularCohomologyπ Rℤ ℤ Rℤ 2)
      (TopPair.singularCohomologyMap resolutionSectionPairMap 2 resolutionThomClass) at h
  rw [h, resolutionSectionThomPullback_relative, map_zsmul]
  rfl

end Smoothability.Kummer
