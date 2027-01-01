/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartSliceEngine
import RicciFlow.Bamler.Structure.LimitRowChartTimesNhd
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitRowSmoothSetSlice
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingChildren

/-! # The limit-row slice engine, proved

`limitRowSliceEngine` proves the frozen `LimitRowSliceEngineStatement E`
(`RegularPartEngineRow.lean`) with no hypotheses, filling the three children of
`limitRowSliceEngine_of_children`: the chart-times neighbourhood (`limitRowChartTimesNhd`), the
regular-star child (`limitRowRegularStar`, on its accepted route) and the smooth-set slice
(`limitRowSmoothSetSlice`, clause (A) of the consumer-tailored fragment of Bamler II
Theorem 9.31).

`centredLimitPastSplitting_of_kernelFloor` then reduces Lane A's
`CentredLimitPastSplittingStatement E` to the single open child
`CentredBaseKernelFloorStatement E`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The limit-row slice engine**, proved. -/
theorem limitRowSliceEngine : LimitRowSliceEngineStatement.{u} E :=
  limitRowSliceEngine_of_children limitRowChartTimesNhd (limitRowRegularStar E)
    limitRowSmoothSetSlice

/-- **`CentredLimitPastSplittingStatement` over the kernel floor alone.** -/
theorem centredLimitPastSplitting_of_kernelFloor
    (hD : CentredBaseKernelFloorStatement.{u} E) :
    CentredLimitPastSplittingStatement.{u} E :=
  centredLimitPastSplitting_of_children limitRowSliceEngine hD

end RicciFlow.Bamler.Structure
