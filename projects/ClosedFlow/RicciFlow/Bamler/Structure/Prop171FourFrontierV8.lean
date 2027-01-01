/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV7
import RicciFlow.Bamler.Structure.CentredLimitCentreChartClosed

/-! # Proposition 17.1 at `n = 4`: the frontier after the backward smooth neighbourhood

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1.
`prop171Gen_four_of_sevenLeaves` (`Prop171FourFrontierV7.lean`) takes Lane C's `hback`.
Lane C has now proved it (`centredLimitSmoothNbhd`), so `hchart` and `hD` close outright
(`centredLimitCentreChart`, `centredBaseKernelFloor`). Proposition 17.1 at `n = 4` rests on
the six leaves below. -/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Proposition 17.1 at `n = 4` over the current six leaves.** Owners: C for `hprod` (7b);
A for `htie` (7a-1), `hid` (7a-2), `htube` (7a-3), `hfloor` (7a-4); B for `hDevWA`. -/
theorem prop171Gen_four_of_sixLeaves
    (htie : CentredLimitSplitTieStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hid : CentredLimitTieIdentitiesStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (htube : CentredLimitFiberTubeStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfloor : CentredLimitFiberFloorLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_sevenLeaves centredLimitSmoothNbhd htie hid htube hfloor hprod hDevWA

end RicciFlow.Bamler.Structure
