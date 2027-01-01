/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalPairingValues
public import Smoothability.Kummer.SurfaceTranslations

/-! # Half-period translations permute the original exceptional cohomology classes -/

public section
noncomputable section

namespace Smoothability.Kummer

/-- The original regular and individual piece restrictions detect every actual rational class. -/
theorem surfaceCohomologyTwo_ext (a b : singularModuleCohomology ℚ 2 Surface)
    (hregular : singularModuleCohomologyMap ℚ 2 (OpenGluing.left kummerGluing) a =
      singularModuleCohomologyMap ℚ 2 (OpenGluing.left kummerGluing) b)
    (hpieces : ∀ i, singularModuleCohomologyMap ℚ 2 (resolutionPieceInclusion i) a =
      singularModuleCohomologyMap ℚ 2 (resolutionPieceInclusion i) b) : a = b := by
  apply surfaceCohomologyTwoGluingEquiv.injective
  apply Prod.ext
  · exact hregular
  · change singularModuleCohomologyMap ℚ 2 (OpenGluing.right kummerGluing) a =
      singularModuleCohomologyMap ℚ 2 (OpenGluing.right kummerGluing) b
    apply (singularModuleCohomologySigmaEquiv ℚ 2
      (fun _ : TorusFixedIndex => resolutionBall)).injective
    funext i
    rw [singularModuleCohomologySigmaEquiv_apply, singularModuleCohomologySigmaEquiv_apply,
      ← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp,
      ← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp]
    exact hpieces i

variable (a : Torus) (ha : -a = a)

/-- The class permutation is proved from the actual global pullback
and the original restrictions. -/
theorem exceptionalRationalClass_translation (i : TorusFixedIndex) :
    singularModuleCohomologyMap ℚ 2 (ContinuousMap.ofClass (surfaceHalfTranslation a ha))
      (exceptionalRationalClass i) =
      exceptionalRationalClass (torusFixedTranslation a ha i) := by
  apply surfaceCohomologyTwo_ext
  · have he : (ContinuousMap.ofClass (surfaceHalfTranslation a ha)).comp
        (OpenGluing.left kummerGluing) =
      (OpenGluing.left kummerGluing).comp
        (ContinuousMap.ofClass (regularHalfTranslation a ha)) := by
      apply ContinuousMap.ext
      exact surfaceHalfTranslation_left a ha
    rw [← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp, he,
      singularModuleCohomologyMap_comp, LinearMap.comp_apply,
      exceptionalRationalClass_restrict_regular, map_zero,
      exceptionalRationalClass_restrict_regular]
  · intro j
    have he : (ContinuousMap.ofClass (surfaceHalfTranslation a ha)).comp
        (resolutionPieceInclusion j) =
      resolutionPieceInclusion (torusFixedTranslation a ha j) := by
      apply ContinuousMap.ext
      exact surfaceHalfTranslation_piece a ha j
    rw [← LinearMap.comp_apply, ← singularModuleCohomologyMap_comp, he]
    by_cases h : torusFixedTranslation a ha j = i
    · subst i
      rw [torusFixedTranslation_involutive, exceptionalRationalClass_restrict,
        exceptionalRationalClass_restrict]
    · have hj : torusFixedTranslation a ha i ≠ j := by
        intro hij
        apply h
        rw [← hij, torusFixedTranslation_involutive]
      rw [exceptionalRationalClass_restrict_other i _ (Ne.symm h),
        exceptionalRationalClass_restrict_other _ j hj]

end Smoothability.Kummer
