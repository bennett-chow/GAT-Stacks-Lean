/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RationalIntersection
public import Smoothability.Topology.OpenGluingRelative

/-! # Relative evaluation of the actual Kummer intersection blocks -/

public section
noncomputable section

namespace Smoothability.Kummer

instance freeAttachmentOpen_rationalCohomologyOne_subsingleton :
    Subsingleton (singularModuleCohomology ℚ 1 freeAttachmentOpen) :=
  (singularModuleEvaluationEquiv 1 ℚ).injective.subsingleton

instance freeAttachmentOpen_rationalCohomologyTwo_subsingleton :
    Subsingleton (singularModuleCohomology ℚ 2 freeAttachmentOpen) :=
  (singularModuleEvaluationEquiv 2 ℚ).injective.subsingleton

instance piecesAttachmentOpen_rationalCohomologyOne_subsingleton :
    Subsingleton (singularModuleCohomology ℚ 1 piecesAttachmentOpen) :=
  (singularModuleCohomologyMap_homeomorph_injective ℚ 1 kummerGluing).subsingleton

instance piecesAttachmentOpen_rationalCohomologyTwo_subsingleton :
    Subsingleton (singularModuleCohomology ℚ 2 piecesAttachmentOpen) :=
  (singularModuleCohomologyMap_homeomorph_injective ℚ 2 kummerGluing).subsingleton

/-- The regular piece's relative pairing, on the inverse-excision image of the global class. -/
@[expose] def regularRelativePairing (u : singularModuleHomology ℚ 4 Surface) :
    LinearMap.BilinForm ℚ (singularModuleCohomology ℚ 2 FreeTorusQuotient) :=
  OpenGluing.leftRelativeForm kummerGluing ℚ u

/-- The resolution pieces' actual relative pairing, with the class induced by global excision. -/
@[expose] def resolutionRelativePairing (u : singularModuleHomology ℚ 4 Surface) :
    LinearMap.BilinForm ℚ (singularModuleCohomology ℚ 2 ResolutionPieces) :=
  OpenGluing.rightRelativeForm kummerGluing ℚ u

/-- Actual relative cup evaluation agrees with the global regular block. -/
theorem regularRelativePairing_eq (u : singularModuleHomology ℚ 4 Surface) :
    regularRelativePairing u = surfaceRegularPairing u := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  have h := OpenGluing.leftRelativeForm_localization kummerGluing ℚ u
    (surfaceCohomologyTwoGluingEquiv.symm (a, 0))
    (surfaceCohomologyTwoGluingEquiv.symm (b, 0))
    (surfaceCohomologyTwoGluingEquiv_symm_right a 0)
  rw [surfaceCohomologyTwoGluingEquiv_symm_left,
    surfaceCohomologyTwoGluingEquiv_symm_left] at h
  exact h

/-- Actual relative cup evaluation agrees with the global exceptional block. -/
theorem resolutionRelativePairing_eq (u : singularModuleHomology ℚ 4 Surface) :
    resolutionRelativePairing u = surfaceResolutionPairing u := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  have h := OpenGluing.rightRelativeForm_localization kummerGluing ℚ u
    (surfaceCohomologyTwoGluingEquiv.symm (0, a))
    (surfaceCohomologyTwoGluingEquiv.symm (0, b))
    (surfaceCohomologyTwoGluingEquiv_symm_left 0 a)
  rw [surfaceCohomologyTwoGluingEquiv_symm_right,
    surfaceCohomologyTwoGluingEquiv_symm_right] at h
  exact h

open DifferentialGeometry.Topology IndexTheory.Donaldson in
/-- The rationalized original integral form is isometric to the two actual relative pairings.
The relative classes are constructed from the given global fundamental class by excision. -/
@[expose] def surfaceIntegralIntersectionRelativeIsometry
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u) :
    ((intersectionForm u).baseChange ℚ).IsometryEquiv
      ((regularRelativePairing (integralHomologyRationalMap Surface 4 u)).prod
        (resolutionRelativePairing (integralHomologyRationalMap Surface 4 u))) := by
  rw [regularRelativePairing_eq, resolutionRelativePairing_eq]
  exact surfaceIntegralIntersectionGluingIsometry u hu

end Smoothability.Kummer
