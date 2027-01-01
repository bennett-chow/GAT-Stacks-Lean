/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathedAssembly

/-! # `L3-DU` over the two open stage children

The stage continuity child is `parabolicStageChartEDist` (proved), so `L3-DU` rests on the same
two children as `L4a′-S⁺`: the stage-row ball and the generic stage ball capture.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`L3-DU` over two children** (stage-row ball, stage ball capture). -/
theorem limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_two
    (hTb : LimitRowWindowStageRowBallStatement'.{u} E)
    (hG : ParabolicStageBallCaptureStatement.{u}) :
    LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'.{u} E :=
  limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_stageChildren hTb hG
    parabolicStageChartEDist

end RicciFlow.Bamler.Structure
