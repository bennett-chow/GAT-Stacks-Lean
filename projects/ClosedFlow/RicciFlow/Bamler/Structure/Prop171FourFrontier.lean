/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Cor172ChainBootClosed
import RicciFlow.Bamler.Structure.TwoSplitConeLinkChartsProved
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitCurrentLeavesV3

/-! # Proposition 17.1 at `n = 4`: the whole frontier in one signature

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1 (`Prop171StatementGen 4`).
`prop171Gen_four_frontier_closed` (`Cor172ChainBootClosed.lean`) takes `hConeLimG`, `hLim` and
`hCharts`. The first and third are now proved with no hypotheses (`codimTwoConeSliceLimitGen`,
`twoSplitConeLinkCharts_proved`), so Proposition 17.1 at `n = 4` rests on `hLim` alone
(`prop171Gen_four_of_hLim`). The hLim(n = 4) assembly v3 reduces `hLim` to nine frozen leaves, so
`prop171Gen_four_of_v3Leaves` prints the whole current frontier. -/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **Proposition 17.1 at `n = 4` over `hLim` alone.** -/
theorem prop171Gen_four_of_hLim
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{u} 4 :=
  prop171Gen_four_frontier_closed codimTwoConeSliceLimitGen hLim twoSplitConeLinkCharts_proved

/-- **Proposition 17.1 at `n = 4` over the nine residual leaves of the hLim(n = 4) assembly v3.**
Owners: C for `hprod` (7b) and `hcap`; B for `hD` and `hDevWA`; A for the other five. -/
theorem prop171Gen_four_of_v3Leaves
    (hsub : CentredLimitCentreSubconvergeStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hchart : CentredLimitCentreChartStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hbase : CentredLimitBaseChangeRicciStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfib : CentredLimitFiberSurvivalStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hW : LimitRowImageWorldlineCloseStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcap : CentredLimitBallCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hD : CentredBaseKernelFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_hLim
    (centredSplitStaticEntropyLimit_four_of_currentLeaves_v3 hsub hchart hbase hfib hprod hW
      hcap hD hDevWA)

end RicciFlow.Bamler.Structure
