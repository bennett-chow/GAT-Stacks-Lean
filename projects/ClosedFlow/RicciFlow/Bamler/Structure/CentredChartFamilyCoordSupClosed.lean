/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupChildren
import RicciFlow.Bamler.Structure.CentredLimitPoleKernelBoundProof
import RicciFlow.Bamler.Structure.CentredRowPolePointKernelBoundProof
import RicciFlow.Bamler.Structure.CentredRowKernelLocalShiftProof
import RicciFlow.Bamler.Structure.CentredRowMapLocalDistanceProof

/-! # The coordinate sup bound of the centred chart family, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, child (a2-i) of 7a-2 (the `C⁰` bound of
the normalized coordinates on compacta, via `P*`-radius control). The tree:
* α1 `centredLimitPoleKernelBound` and α2a `centredRowPolePointKernelBound` are proved;
* α2b-i `centredRowMapLocalDistance` is proved, so α2b `centredRowKernelLocalShift` is too;
* hence α2 `centredRowPoleKernelBound`, (α) `centredChartFamilyPStarRadius`, and the
  coordinate sup bound `centredChartFamilyCoordSup` hold with no hypotheses. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **α2b, proved.** -/
theorem centredRowKernelLocalShift : CentredRowKernelLocalShiftStatement.{u} E :=
  centredRowKernelLocalShift_of_mapDistance centredRowMapLocalDistance

/-- **α2, proved.** -/
theorem centredRowPoleKernelBound : CentredRowPoleKernelBoundStatement.{u} E :=
  centredRowPoleKernelBound_of_children centredRowPolePointKernelBound centredRowKernelLocalShift

/-- **(α) the `P*`-radius bound, proved.** -/
theorem centredChartFamilyPStarRadius : CentredChartFamilyPStarRadiusStatement.{u} E :=
  centredChartFamilyPStarRadius_of_children centredLimitPoleKernelBound centredRowPoleKernelBound

/-- **(a2-i) the coordinate sup bound, proved.** -/
theorem centredChartFamilyCoordSup : CentredChartFamilyCoordSupStatement.{u} E :=
  centredChartFamilyCoordSup_of_pstarRadius centredChartFamilyPStarRadius

end RicciFlow.Bamler.Structure
