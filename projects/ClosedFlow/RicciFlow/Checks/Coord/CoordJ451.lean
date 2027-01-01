/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConvergenceChartSliceExitSplit

/-! # Axiom check J451: (X) chartwise exit step, split into (X-1) proved and (X-2L)

`convergenceChart_eventually_inner_le_sq_mul_pull` (X-1) is proved; (X) is closed over (X-2)
`ConvergenceChartSliceExitStageStatement`, and (X-2) over the one-link child (X-2L)
`ConvergenceChartSliceExitLinkStatement`; B1-iii over (S-1), (X-2) or (X-2L), (ii-b).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.convergenceChart_eventually_inner_le_sq_mul_pull
#print axioms RicciFlow.Bamler.Structure.convergenceChartSliceExit_of_stage
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_rebase_exitStage
#print axioms RicciFlow.Bamler.Structure.convergenceChartSliceExitStage_of_link
#print axioms RicciFlow.Bamler.Structure.convergenceChartSliceExit_of_link
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_rebase_exitLink
