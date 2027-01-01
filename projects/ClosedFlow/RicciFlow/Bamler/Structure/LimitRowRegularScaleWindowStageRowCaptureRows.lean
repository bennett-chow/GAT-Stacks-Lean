/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureProof
import RicciFlow.Bamler.Structure.Thm1528WindowNeighbourhoodProof

/-! # `L4a′-S⁺` over two children: the rows child discharged

`LimitRowWindowRowsThm924Statement'` is the type of `selbr_window_rows_thm924`, verbatim; its
constant closure is clean (`Checks/ClaudeC/Thm924ClosureAudit001.lean`). So `L4a′-S⁺` rests on
the stage-row ball child and the generic stage ball capture.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rows child of `L4a′-S⁺`: it is `selbr_window_rows_thm924`. -/
theorem limitRowWindowRowsThm924' : LimitRowWindowRowsThm924Statement'.{u} E :=
  fun hlim => selbr_window_rows_thm924 hlim

/-- **`L4a′-S⁺` over two children** (stage-row ball, stage ball capture). -/
theorem limitRowRegularScaleWindowStageRowCaptureNbhd'_of_two
    (hT : LimitRowWindowStageRowBallStatement'.{u} E)
    (hG : ParabolicStageBallCaptureStatement.{u}) :
    LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'.{u} E :=
  limitRowRegularScaleWindowStageRowCaptureNbhd'_of_three limitRowWindowRowsThm924' hT hG

end RicciFlow.Bamler.Structure
