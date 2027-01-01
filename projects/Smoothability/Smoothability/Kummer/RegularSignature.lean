/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RelativeSymmetry
public import Smoothability.Kummer.RegularConjugationLocalDegree
public import Smoothability.Topology.RelativeSymmetrySign
public import Smoothability.LinearAlgebra.BilinearForm.InertiaBaseChange

/-! # The regular Kummer intersection block has signature zero -/

public section
noncomputable section

open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Partial conjugation negates all integer relative four-classes of the regular piece. -/
theorem regularPartialConjugationHomologyEquiv_integer_neg
    (c : relativeModuleHomology ℤ (OpenGluing.leftRelativePair freeAttachmentOpen) 4) :
    regularPartialConjugationHomologyEquiv ℤ 4 c = -c := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 Surface
  have hf : TopPair.Hom.fst regularPartialConjugationPairIso.hom =
      TopCat.ofHom (ContinuousMap.ofClass regularPartialConjugation) := by
    erw [regularPartialConjugationPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst]
  exact relativeHomologyMap_neg_of_local_detection
    (OpenGluing.leftRelativePair freeAttachmentOpen) regularPartialConjugationPairIso.hom
    regularPartialConjugation hf regularCorePoint
    (by rintro ⟨a, ha⟩; exact regularCorePoint_not_mem_overlap (ha ▸ a.property))
    regularPartialConjugation_corePoint 4
    (regularRelative_local_injective u hu regularCorePoint regularCorePoint_not_mem_overlap)
    localHomologyHomeomorphMap_regularPartialConjugation c

/-- The rational class used by the original pairing has the same proved negative action. -/
theorem regularPartialConjugationHomologyEquiv_rationalClass_neg
    (u : integralSingularHomology 4 Surface) :
    regularPartialConjugationHomologyEquiv ℚ 4
        (OpenGluing.leftRelativeClass kummerGluing ℚ 4 (integralHomologyRationalMap Surface 4 u)) =
      -OpenGluing.leftRelativeClass kummerGluing ℚ 4 (integralHomologyRationalMap Surface 4 u) := by
  have h := relativeHomologyIntegerCast_naturality ℚ
    (OpenGluing.leftRelativePair freeAttachmentOpen) regularPartialConjugationPairIso.hom 4
    (regularIntegralRelativeClass u)
  change relativeHomologyIntegerCast ℚ (OpenGluing.leftRelativePair freeAttachmentOpen) 4
    (regularPartialConjugationHomologyEquiv ℤ 4 (regularIntegralRelativeClass u)) =
    regularPartialConjugationHomologyEquiv ℚ 4
      (relativeHomologyIntegerCast ℚ (OpenGluing.leftRelativePair freeAttachmentOpen) 4
        (regularIntegralRelativeClass u)) at h
  rw [regularPartialConjugationHomologyEquiv_integer_neg, map_neg,
    regularIntegralRelativeClass_rational] at h
  exact h.symm

local instance regularSignatureCohomologyOne :
    Subsingleton (singularModuleCohomology ℚ 1
      (OpenGluing.leftRelativePair freeAttachmentOpen).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology ℚ 1 freeAttachmentOpen))

local instance regularSignatureCohomologyTwo :
    Subsingleton (singularModuleCohomology ℚ 2
      (OpenGluing.leftRelativePair freeAttachmentOpen).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology ℚ 2 freeAttachmentOpen))

/-- Pullback by the actual symmetry negates the original regular relative pairing. -/
theorem regularRelativePairing_conjugation_neg (u : integralSingularHomology 4 Surface)
    (a b : singularModuleCohomology ℚ 2 FreeTorusQuotient) :
    regularRelativePairing (integralHomologyRationalMap Surface 4 u)
      (singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass regularPartialConjugation) a)
      (singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass regularPartialConjugation) b) =
      -regularRelativePairing (integralHomologyRationalMap Surface 4 u) a b := by
  rw [regularRelativePairing_conjugation, regularPartialConjugationHomologyEquiv_rationalClass_neg,
    relativeIntersectionForm_neg]
  rfl

/-- Actual pullback by the regular symmetry is a cohomology equivalence. -/
@[expose] def regularCohomologyConjugationEquiv :
    singularModuleCohomology ℚ 2 FreeTorusQuotient ≃ₗ[ℚ]
      singularModuleCohomology ℚ 2 FreeTorusQuotient :=
  LinearEquiv.ofBijective
    (singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass regularPartialConjugation))
    ⟨singularModuleCohomologyMap_homeomorph_injective ℚ 2 regularPartialConjugation,
      LinearMap.injective_iff_surjective.mp
        (singularModuleCohomologyMap_homeomorph_injective ℚ 2 regularPartialConjugation)⟩

/-- The actual geometric regular block is isometric to its negative. -/
@[expose] def regularRelativePairingNegIsometry (u : integralSingularHomology 4 Surface) :
    (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).IsometryEquiv
      (-regularRelativePairing (integralHomologyRationalMap Surface 4 u)) where
  toLinearEquiv := regularCohomologyConjugationEquiv
  map_app' a b := by
    change -regularRelativePairing (integralHomologyRationalMap Surface 4 u)
      (singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass regularPartialConjugation) a)
      (singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass regularPartialConjugation) b) = _
    rw [regularRelativePairing_conjugation_neg, neg_neg]

/-- Equal positive and negative indices give signature zero for the original rational block. -/
theorem regularRelativePairing_signature_zero (u : integralSingularHomology 4 Surface) :
    (sigPos (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).toQuadraticMap : ℤ) -
      sigNeg (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).toQuadraticMap =
        0 := by
  have he := QuadraticMap.Equivalent.sigPos_eq
    ⟨(regularRelativePairingNegIsometry u).toQuadraticMap⟩
  rw [LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg] at he
  rw [he, sub_self]

/-- The ordinary real extension of the same actual block also has signature zero. -/
theorem regularRelativePairing_real_signature_zero (u : integralSingularHomology 4 Surface) :
    let B := (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).baseChange ℝ
    (sigPos B.toQuadraticMap : ℤ) - sigNeg B.toQuadraticMap = 0 := by
  dsimp only
  have he := QuadraticMap.Equivalent.sigPos_eq
    ⟨((regularRelativePairingNegIsometry u).baseChange ℝ).toQuadraticMap⟩
  rw [LinearMap.BilinForm.baseChange_neg, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg] at he
  rw [he, sub_self]

/-- The actual regular relative pairing is symmetric, by its original integral comparison. -/
theorem regularRelativePairing_isSymm (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).IsSymm := by
  let e := surfaceIntegralIntersectionRelativeIsometry u hu
  have hs : ((intersectionForm u).baseChange ℚ).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LinearMap.BilinForm.IsSymm.baseChange ℚ
      (LinearMap.BilinForm.isSymm_iff.mp (intersectionForm_isSymm u)))
  have hp : ((regularRelativePairing (integralHomologyRationalMap Surface 4 u)).prod
      (resolutionRelativePairing (integralHomologyRationalMap Surface 4 u))).IsSymm := by
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    exact (e.map_app' a b).trans ((hs.eq a b).trans (e.map_app' b a).symm)
  constructor
  intro a b
  simpa only [LinearMap.BilinForm.prod_apply, map_zero, LinearMap.zero_apply, add_zero]
    using hp.eq (a, 0) (b, 0)

/-- The regular relative block is nondegenerate for every actual fundamental class. -/
theorem regularRelativePairing_nondegenerate (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).Nondegenerate := by
  rw [regularRelativePairing_eq]
  exact (surface_geometricBlocks_nondegenerate u hu).1

/-- Its six-dimensional actual rational pairing has three positive and three negative directions. -/
theorem regularRelativePairing_inertia (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    sigPos (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).toQuadraticMap = 3 ∧
      sigNeg (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).toQuadraticMap =
        3 := by
  let B := regularRelativePairing (integralHomologyRationalMap Surface 4 u)
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hf : LinearMap.flip B = B := by
    ext a b
    exact (regularRelativePairing_isSymm u hu).eq b a
  have hn := (regularRelativePairing_nondegenerate u hu).toQuadraticMap hf
  have hc := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  rw [hn.radical_eq_bot, finrank_bot, add_zero,
    freeQuotient_rationalCohomologyTwo_finrank] at hc
  have hz := regularRelativePairing_signature_zero u
  change (sigPos B.toQuadraticMap : ℤ) - sigNeg B.toQuadraticMap = 0 at hz
  change sigPos B.toQuadraticMap = 3 ∧ sigNeg B.toQuadraticMap = 3
  omega

/-- The real scalar extension of the same actual block has inertia (3,3). -/
theorem regularRelativePairing_real_inertia (u : integralSingularHomology 4 Surface)
    (hu : IsFundamentalClass4 u) :
    let B := (regularRelativePairing (integralHomologyRationalMap Surface 4 u)).baseChange ℝ
    sigPos B.toQuadraticMap = 3 ∧ sigNeg B.toQuadraticMap = 3 := by
  dsimp only
  obtain ⟨hp, hn⟩ := LinearMap.BilinForm.inertia_baseChange
    (K := ℝ) (regularRelativePairing (integralHomologyRationalMap Surface 4 u))
    (regularRelativePairing_isSymm u hu)
  rw [hp, hn]
  exact regularRelativePairing_inertia u hu

end Smoothability.Kummer
