/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TranslationFixedPoint
public import Smoothability.Kummer.Topology
public import Smoothability.Kummer.SimplyConnected
public import Smoothability.Topology.LocalIdentityFundamentalClass

/-! # Half-period translations preserve the original global orientation -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

local instance translationRegularT2 : T2Space FreeTorusQuotient :=
  (OpenGluing.isOpenEmbedding_left kummerGluing).isEmbedding.t2Space

variable (a : Torus) (ha : -a = a) (c : ℂ × ℂ) (hc : torusProjection (2 • c) = a)
  (ha0 : a ≠ 0)

/-- The affine reflection has local degree plus one in the original punctured cover. -/
theorem localHomologyHomeomorphMap_puncturedTranslationReflection
    (z : integralRelativeHomology 4
      ({(⟨c, translationVectorCenter_not_singular a c hc ha0⟩ : PuncturedVectorSpace)}ᶜ :
        Set PuncturedVectorSpace)) :
    localHomologyHomeomorphMap 4 (puncturedTranslationReflection a ha c hc)
      ⟨c, translationVectorCenter_not_singular a c hc ha0⟩
      (puncturedTranslationReflection_fixed a ha c hc ha0) z = z := by
  let i : C(PuncturedVectorSpace, ℂ × ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := isClosed_singularVectorSet.isOpen_compl.isOpenEmbedding_subtypeVal
  have hcomm : i.comp (ContinuousMap.ofClass (puncturedTranslationReflection a ha c hc)) =
      (ContinuousMap.ofClass (vectorPointReflection c)).comp i := rfl
  exact (localHomologyHomeomorphMap_id_iff_of_openEmbedding 4 i hi
    (puncturedTranslationReflection a ha c hc) (vectorPointReflection c)
    ⟨c, translationVectorCenter_not_singular a c hc ha0⟩
    (puncturedTranslationReflection_fixed a ha c hc ha0) (vectorPointReflection_fixed c)
    hcomm).mpr (localHomologyHomeomorphMap_vectorPointReflection c) z

/-- The covering comparison gives local degree plus one at the actual regular fixed point. -/
theorem localHomologyHomeomorphMap_regularHalfTranslation
    (z : integralRelativeHomology 4
      ({regularVectorProjection ⟨c, translationVectorCenter_not_singular a c hc ha0⟩}ᶜ :
        Set FreeTorusQuotient)) :
    localHomologyHomeomorphMap 4 (regularHalfTranslation a ha)
      (regularVectorProjection ⟨c, translationVectorCenter_not_singular a c hc ha0⟩)
      (regularHalfTranslation_fixed a ha c hc ha0) z = z := by
  have hcomm : regularVectorProjection.comp
      (ContinuousMap.ofClass (puncturedTranslationReflection a ha c hc)) =
    (ContinuousMap.ofClass (regularHalfTranslation a ha)).comp regularVectorProjection := by
    apply ContinuousMap.ext
    exact regularVectorProjection_translationReflection a ha c hc
  exact (localHomologyHomeomorphMap_id_iff_of_localHomeomorph 4 regularVectorProjection
    isCoveringMap_regularVectorProjection.isLocalHomeomorph
    (puncturedTranslationReflection a ha c hc) (regularHalfTranslation a ha)
    (puncturedTranslationReflection_involutive a ha c hc)
    ⟨c, translationVectorCenter_not_singular a c hc ha0⟩
    (puncturedTranslationReflection_fixed a ha c hc ha0)
    (regularHalfTranslation_fixed a ha c hc ha0) hcomm).mp
      (localHomologyHomeomorphMap_puncturedTranslationReflection a ha c hc ha0) z

include ha0 in
/-- Each nontrivial half-period translation preserves the actual integral global class. -/
theorem surfaceHalfTranslation_preserves_fundamentalClass
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u) :
    integralSingularHomologyMap 4 (ContinuousMap.ofClass (surfaceHalfTranslation a ha)) u = u := by
  obtain ⟨c, hc⟩ := exists_translation_vector_center a
  let x : FreeTorusQuotient :=
    regularVectorProjection ⟨c, translationVectorCenter_not_singular a c hc ha0⟩
  have hx : regularHalfTranslation a ha x = x := regularHalfTranslation_fixed a ha c hc ha0
  have hy : surfaceHalfTranslation a ha (OpenGluing.left kummerGluing x) =
      OpenGluing.left kummerGluing x := by
    rw [surfaceHalfTranslation_left, hx]
  have hcomm : (OpenGluing.left kummerGluing).comp
      (ContinuousMap.ofClass (regularHalfTranslation a ha)) =
    (ContinuousMap.ofClass (surfaceHalfTranslation a ha)).comp
      (OpenGluing.left kummerGluing) := by
    apply ContinuousMap.ext
    intro y
    exact (surfaceHalfTranslation_left a ha y).symm
  apply integralFundamentalClass_map_eq_of_local_identity (surfaceHalfTranslation a ha)
    (OpenGluing.left kummerGluing x) hy _ u hu
  exact (localHomologyHomeomorphMap_id_iff_of_openEmbedding 4 (OpenGluing.left kummerGluing)
    (OpenGluing.isOpenEmbedding_left kummerGluing) (regularHalfTranslation a ha)
    (surfaceHalfTranslation a ha) x hx hy hcomm).mp
      (localHomologyHomeomorphMap_regularHalfTranslation a ha c hc ha0)

end Smoothability.Kummer
