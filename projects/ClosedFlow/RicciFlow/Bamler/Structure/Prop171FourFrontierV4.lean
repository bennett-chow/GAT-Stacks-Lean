/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontier
import RicciFlow.Bamler.Structure.CentredLimitCentreSubconvergeProof
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineStaticProof
import RicciFlow.Bamler.Structure.CentredLimitBallCaptureClosed

/-! # Proposition 17.1 at `n = 4`: the current open frontier

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1 (`Prop171StatementGen 4`).
`prop171Gen_four_of_v3Leaves` (`Prop171FourFrontier.lean`) takes nine leaves. Three are now
proved with no hypotheses: `centredLimitCentreSubconverge` (`hsub`),
`limitRowImageWorldlineClose` (`hW`) and Lane C's `centredLimitBallCapture` (`hcap`). So
Proposition 17.1 at `n = 4` rests on the six leaves below. -/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Proposition 17.1 at `n = 4` over the six open leaves.** Owners: A for `hchart`, `hbase`,
`hfib`; C for `hprod` (7b); B for `hD` and `hDevWA`. -/
theorem prop171Gen_four_of_openLeaves
    (hchart : CentredLimitCentreChartStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hbase : CentredLimitBaseChangeRicciStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfib : CentredLimitFiberSurvivalStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hD : CentredBaseKernelFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_v3Leaves centredLimitCentreSubconverge hchart hbase hfib hprod
    limitRowImageWorldlineClose centredLimitBallCapture hD hDevWA

end RicciFlow.Bamler.Structure
