/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathedKernel
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathedPass

/-! # `L3-DU` over the three stage children

`limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_stageChildren` proves `L3-DU`
(`LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'`) over the three open stage
children of `L4a′-S⁺` (`LimitRowRegularScaleWindowStageRowCaptureProof.lean`), verbatim:
`LimitRowWindowStageRowBallStatement'`, `ParabolicStageBallCaptureStatement` and
`ParabolicStageChartEDistStatement`. The two new children of
`limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_children` are proved:
`limitRowStaticWorldlineKernelLower` (`DU-K`) and `limitRowWindowDensityPass` (`DU-V`).
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`L3-DU` over the three stage children** (see the module docstring). -/
theorem limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_stageChildren
    (hTb : LimitRowWindowStageRowBallStatement'.{u} E)
    (hG : ParabolicStageBallCaptureStatement.{u})
    (hE : ParabolicStageChartEDistStatement.{u}) :
    LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'.{u} E :=
  limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_children
    limitRowStaticWorldlineKernelLower limitRowWindowDensityPass hTb hG hE

end RicciFlow.Bamler.Structure
