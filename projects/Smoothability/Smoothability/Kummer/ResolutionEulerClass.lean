/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionSectionThomPullback

/-! # The cohomological Euler class of the exceptional resolution is minus two

The zero-section pullback of the actual integral Thom image is minus twice the projective-line
class normalized by positive local complex winding. The total-space Thom image is the pullback
of this same class along the original base projection. No intersection evaluation is assumed.
-/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.Kummer

/-- The original zero section, using the actual exceptional fibre homeomorphism. -/
@[expose] def resolutionZeroSection : C(ProjectiveLine, Resolution) :=
  (ContinuousMap.subtypeVal {x | resolutionMap x = coneVertex}).comp
    (ContinuousMap.ofClass exceptionalProjectiveLineHomeomorph.symm)

/-- The zero section is a right inverse of the original base projection. -/
@[simp]
theorem resolutionBase_zeroSection (p : ProjectiveLine) :
    resolutionBase (resolutionZeroSection p) = p :=
  exceptionalProjectiveLineHomeomorph.apply_symm_apply p

/-- The zero section has zero fibre coordinate in the original first chart. -/
theorem resolutionZeroSection_left (t : ℂ) :
    resolutionZeroSection (projectiveLineLeft t) =
      OpenGluing.left resolutionTransition (0, t) := by
  have h : exceptionalProjectiveLineHomeomorph
      ⟨OpenGluing.left resolutionTransition (0, t), by simp⟩ = projectiveLineLeft t := by
    simp
  exact congrArg Subtype.val (exceptionalProjectiveLineHomeomorph.symm_apply_eq.mpr h.symm)

/-- The zero section has zero fibre coordinate in the original second chart. -/
theorem resolutionZeroSection_right (t : ℂ) :
    resolutionZeroSection (projectiveLineRight t) =
      OpenGluing.right resolutionTransition (0, t) := by
  have h : exceptionalProjectiveLineHomeomorph
      ⟨OpenGluing.right resolutionTransition (0, t), by simp⟩ = projectiveLineRight t := by
    simp
  exact congrArg Subtype.val (exceptionalProjectiveLineHomeomorph.symm_apply_eq.mpr h.symm)

/-- Pullback by the actual base projection is an integral cohomology equivalence. -/
@[expose] def resolutionBaseCohomologyEquiv :
    singularModuleCohomology ℤ 2 ProjectiveLine ≃ₗ[ℤ] singularModuleCohomology ℤ 2 Resolution :=
  singularModuleCohomologyHomotopyEquiv ℤ 2 resolutionProjectiveLineHomotopyEquiv

/-- The equivalence computes by the original base projection. -/
@[simp]
theorem resolutionBaseCohomologyEquiv_apply (a : singularModuleCohomology ℤ 2 ProjectiveLine) :
    resolutionBaseCohomologyEquiv a = singularModuleCohomologyMap ℤ 2 resolutionBase a := by
  have h : resolutionProjectiveLineHomotopyEquiv.toFun = resolutionBase := by
    ext x
    exact resolutionProjectiveLineHomotopyEquiv_apply x
  rw [resolutionBaseCohomologyEquiv, singularModuleCohomologyHomotopyEquiv_apply, h]

/-- Every actual section pulls base classes back to themselves. -/
theorem resolutionSection_pullback_base (s : C(ProjectiveLine, Resolution))
    (hs : ∀ p, resolutionBase (s p) = p) (a : singularModuleCohomology ℤ 2 ProjectiveLine) :
    singularModuleCohomologyMap ℤ 2 s (singularModuleCohomologyMap ℤ 2 resolutionBase a) = a := by
  have h : resolutionBase.comp s = ContinuousMap.id ProjectiveLine := by ext p; exact hs p
  rw [← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp, h,
    singularModuleCohomologyMap_id, LinearMap.id_apply]

/-- The actual section pullback is the inverse of the original base cohomology equivalence. -/
theorem resolutionSection_pullback_eq (s : C(ProjectiveLine, Resolution))
    (hs : ∀ p, resolutionBase (s p) = p) (a : singularModuleCohomology ℤ 2 Resolution) :
    singularModuleCohomologyMap ℤ 2 s a = resolutionBaseCohomologyEquiv.symm a := by
  obtain ⟨b, rfl⟩ := resolutionBaseCohomologyEquiv.surjective a
  rw [LinearEquiv.symm_apply_apply, resolutionBaseCohomologyEquiv_apply,
    resolutionSection_pullback_base s hs]

/-- The Thom image in the actual total space is minus twice the pullback of the base generator. -/
theorem resolutionThomAbsoluteClass_eq :
    resolutionThomAbsoluteClass =
      (-2 : ℤ) • singularModuleCohomologyMap ℤ 2 resolutionBase
        projectiveLineCohomologyGenerator := by
  have h := resolutionSectionThomPullback_absolute
  rw [resolutionSection_pullback_eq resolutionSection resolutionBase_section] at h
  apply resolutionBaseCohomologyEquiv.symm.injective
  rw [map_zsmul, ← resolutionBaseCohomologyEquiv_apply, LinearEquiv.symm_apply_apply]
  exact h

/-- The Euler class is the pullback of the original Thom image along the actual zero section. -/
@[expose] def resolutionEulerClass : singularModuleCohomology ℤ 2 ProjectiveLine :=
  singularModuleCohomologyMap ℤ 2 resolutionZeroSection resolutionThomAbsoluteClass

/-- The exceptional line bundle's Euler class is minus twice the normalized integral generator. -/
theorem resolutionEulerClass_eq :
    resolutionEulerClass = (-2 : ℤ) • projectiveLineCohomologyGenerator := by
  rw [resolutionEulerClass, resolutionThomAbsoluteClass_eq, map_zsmul,
    resolutionSection_pullback_base resolutionZeroSection resolutionBase_zeroSection]

/-- In the coordinate determined by the original right complex chart, the Euler class
has coordinate minus two. -/
theorem resolutionEulerClass_coordinate :
    projectiveLineCohomologyEquiv resolutionEulerClass = -2 := by
  rw [resolutionEulerClass_eq, map_zsmul, projectiveLineCohomologyEquiv_generator]
  norm_num

end Smoothability.Kummer
