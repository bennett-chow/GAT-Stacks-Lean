/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528WindowStarCompareProof
import RicciFlow.Bamler.Structure.Thm1528WindowNeighbourhoodProof

/-! # The window children of Lemma 15.28 and Theorem 15.60, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 15.28 (`Lem_tdrrm`) on the
windows of the limit rows, and its use in the proof of Theorem 15.60. Composition only:
the window star-compare and compare steps (`thm1528WindowStarCompare`,
`thm1560WindowCompare`) and the window spatial-modulus, neighbourhood and smoothness
children are proved, so the family extensions, `Thm1528RadiusSelectionStatement` and
`Thm1560WindowRadiusStatement` hold outright.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Lemma 15.28 window family extension**, with no open children. -/
theorem thm1528WindowFamilyExtension : Thm1528WindowFamilyExtensionStatement.{u} E :=
  thm1528WindowFamilyExtension_of_children thm1528WindowSpatialModulus
    thm1528WindowNeighbourhood

/-- **The Theorem 15.60 window family extension**, with no open children. -/
theorem thm1560WindowFamilyExtension : Thm1560WindowFamilyExtensionStatement.{u} E :=
  thm1560WindowFamilyExtension_of_children thm1560WindowSmooth thm1560WindowModulus
    thm1560WindowNeighbourhood

/-- **Radius selection for Lemma 15.28 on the limit rows**, with no open children. -/
theorem thm1528RadiusSelection : Thm1528RadiusSelectionStatement.{u} E :=
  thm1528RadiusSelection_of_windowChildren thm1528WindowStarCompare
    thm1528WindowFamilyExtension

/-- **The Theorem 15.60 window radius**, with no open children. -/
theorem thm1560WindowRadius : Thm1560WindowRadiusStatement.{u} E :=
  thm1560WindowRadius_of_windowChildren thm1560WindowCompare thm1560WindowFamilyExtension

end RicciFlow.Bamler.Structure
