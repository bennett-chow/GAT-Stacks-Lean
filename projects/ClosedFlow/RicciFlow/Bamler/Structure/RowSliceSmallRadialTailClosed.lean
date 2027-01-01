/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceSmallRadialTailAveragedProof
import RicciFlow.Bamler.Structure.RowSliceRadialDefectsAveragedProof
import RicciFlow.Bamler.Structure.RowSliceRadialTestSliceBoundProof
import RicciFlow.Bamler.Structure.RowSliceTailBookkeepingProof

/-!
# The averaged small-`q` row tail, closed

`rowSliceSmallRadialTailLevelTwo_of_averagedChildren` closes
`RowSliceSmallRadialTailLevelTwoStatement` over five children. All five are now proved:
`rowSliceRadialTestSliceBound`, `rowSliceRadialTestMeasurable`, `rowSliceDriftDefectAveraged`,
`rowSliceGradientDefectAveraged` and `rowSliceSmallMassTimeRegularity`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The averaged small-`q` row tail at `Δ = 2`, with no open hypotheses. -/
theorem rowSliceSmallRadialTailLevelTwo : RowSliceSmallRadialTailLevelTwoStatement.{u} E :=
  rowSliceSmallRadialTailLevelTwo_of_averagedChildren rowSliceRadialTestSliceBound
    rowSliceRadialTestMeasurable rowSliceDriftDefectAveraged rowSliceGradientDefectAveraged
    rowSliceSmallMassTimeRegularity

end RicciFlow.Bamler.Structure
