/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SurfaceTranslations
public import Smoothability.Kummer.VectorPointReflectionDegree
public import Smoothability.Kummer.RegularCovering

/-! # Regular fixed points and their actual vector lifts under half-period translation -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- Every torus translation parameter has an actual vector half-lift. -/
theorem exists_translation_vector_center (a : Torus) :
    ∃ c : ℂ × ℂ, torusProjection (2 • c) = a := by
  obtain ⟨b, hb⟩ := torusProjection_surjective a
  refine ⟨(1 / 2 : ℂ) • b, ?_⟩
  have h : (2 : ℕ) • ((1 / 2 : ℂ) • b) = b := by
    rw [two_nsmul, ← add_smul]
    norm_num
  rw [h, hb]

variable (a : Torus) (ha : -a = a) (c : ℂ × ℂ) (hc : torusProjection (2 • c) = a)

include hc in
/-- The affine reflection projects to translation followed by the sign involution. -/
theorem torusProjection_vectorPointReflection (z : ℂ × ℂ) :
    torusProjection (vectorPointReflection c z) = a - torusProjection z := by
  change torusProjection (2 • c - z) = _
  rw [map_sub, hc]

include ha hc in
/-- The original puncture set is invariant under the actual affine reflection. -/
theorem vectorPointReflection_mem_singular_iff (z : ℂ × ℂ) :
    vectorPointReflection c z ∈ singularVectorSet ↔ z ∈ singularVectorSet := by
  have hp (w : ℂ × ℂ) (hw : w ∈ singularVectorSet) :
      vectorPointReflection c w ∈ singularVectorSet := by
    obtain ⟨i, hi⟩ := hw
    refine ⟨torusFixedTranslation a ha i, ?_⟩
    rw [torusFixedPoint_translation, torusProjection_vectorPointReflection a c hc, ← hi,
      sub_eq_add_neg, torusFixedPoint_fixed]
  constructor
  · intro hz
    simpa only [vectorPointReflection_involutive c z] using hp _ hz
  · exact hp z

/-- Restrict the actual affine reflection to the original punctured covering space. -/
@[expose] def puncturedTranslationReflection : PuncturedVectorSpace ≃ₜ PuncturedVectorSpace :=
  (vectorPointReflection c).subtype fun z =>
    (not_congr (vectorPointReflection_mem_singular_iff a ha c hc z)).symm

theorem puncturedTranslationReflection_involutive :
    Function.Involutive (puncturedTranslationReflection a ha c hc) := by
  intro z
  apply Subtype.ext
  exact vectorPointReflection_involutive c z.val

/-- The quotient covering intertwines affine reflection and the original half-translation. -/
theorem regularVectorProjection_translationReflection (z : PuncturedVectorSpace) :
    regularVectorProjection (puncturedTranslationReflection a ha c hc z) =
      regularHalfTranslation a ha (regularVectorProjection z) := by
  apply freeTorusQuotientInclusion_injective
  rw [regularHalfTranslation_inclusion]
  change torusQuotientMk (torusProjection (vectorPointReflection c z.val)) =
    torusQuotientMk (a + torusProjection z.val)
  rw [torusProjection_vectorPointReflection a c hc]
  apply (torusQuotientMk_eq_iff _ _).mpr
  right
  rw [neg_add, ha, sub_eq_add_neg]

include hc in
/-- For a nonzero half-period translation, its half-lift lies in the regular covering space. -/
theorem translationVectorCenter_not_singular (ha0 : a ≠ 0) : c ∉ singularVectorSet := by
  rintro ⟨i, hi⟩
  apply ha0
  rw [← hc, map_nsmul, ← hi, two_nsmul]
  simpa only [torusFixedPoint_fixed] using neg_add_cancel (torusFixedPoint i)

/-- The specified point of the original vector cover is fixed by its affine reflection. -/
theorem puncturedTranslationReflection_fixed (ha0 : a ≠ 0) :
    puncturedTranslationReflection a ha c hc
      ⟨c, translationVectorCenter_not_singular a c hc ha0⟩ =
    ⟨c, translationVectorCenter_not_singular a c hc ha0⟩ :=
  Subtype.ext (vectorPointReflection_fixed c)

/-- Its image is an actual regular fixed point of the half-period translation. -/
theorem regularHalfTranslation_fixed (ha0 : a ≠ 0) :
    regularHalfTranslation a ha
      (regularVectorProjection ⟨c, translationVectorCenter_not_singular a c hc ha0⟩) =
    regularVectorProjection ⟨c, translationVectorCenter_not_singular a c hc ha0⟩ := by
  rw [← regularVectorProjection_translationReflection a ha c hc,
    puncturedTranslationReflection_fixed a ha c hc ha0]

end Smoothability.Kummer
