/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueCapture
import RicciFlow.Bamler.Structure.LimitRowWindowBasePStarCapture
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityReduction
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathedTwo
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueChartProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureRows
import RicciFlow.Bamler.Structure.ParabolicStageBallCapture
import RicciFlow.Bamler.Structure.LimitRowWindowStageRowBall

/-! # `PointLimit′`, proved outright

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7248–7285. The window route
`limitRowRegularScalePointLimit'_of_glueChildren` over
* `L1` = `limitRowRegularScaleWindowBase'` (proved);
* `L3` = `L3-D` = `L3-DU` over the stage-row ball and the stage ball capture (both proved);
* `L4a″` = `L4a′-S⁺` over the same two leaves (both proved).

No declaration from `LimitRowRegularScaleSubconverge′` or its downstream is used here.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `L3` (window survival), proved. -/
theorem limitRowRegularScaleWindowSurvival' :
    LimitRowRegularScaleWindowSurvivalStatement'.{u} E :=
  limitRowRegularScaleWindowSurvival'_of_density <|
    limitRowRegularScaleWindowSurvivalDensity'_of_unscathed <|
      limitRowRegularScaleWindowSurvivalDensityUnscathed'_of_two limitRowWindowStageRowBall
        parabolicStageBallCapture

/-- `L4a″` (window glue chart), proved. -/
theorem limitRowRegularScaleWindowGlueChart' :
    LimitRowRegularScaleWindowGlueChartStatement'.{u} E :=
  limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd <|
    limitRowRegularScaleWindowStageRowCaptureNbhd'_of_two limitRowWindowStageRowBall
      parabolicStageBallCapture

/-- **`PointLimit′`, proved outright.** -/
theorem limitRowRegularScalePointLimit' : LimitRowRegularScalePointLimitStatement'.{u} E :=
  limitRowRegularScalePointLimit'_of_glueChildren limitRowRegularScaleWindowBase'
    limitRowRegularScaleWindowSurvival' limitRowRegularScaleWindowGlueChart'

end RicciFlow.Bamler.Structure
