/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitBaseChangeRicciClosed
import RicciFlow.Bamler.Structure.CentredLimitCentreChartSurvival
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorCentreChart

/-! # Proposition 17.1 at `n = 4`: `hchart` and `hD` through Lane C's survival statements

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1.
`prop171Gen_four_of_fiveLeaves` (`CentredLimitBaseChangeRicciClosed.lean`) takes `hchart`,
`hfib`, `hprod`, `hD`, `hDevWA`.
`hchart` rests on Lane C's backward and centre-forward survival
(`centredLimitCentreChart_of_survival`), and Lane B's kernel floor `hD` rests on `hchart` alone
(`centredBaseKernelFloor_of_centreChart`). So Proposition 17.1 at `n = 4` rests on the five
leaves below. -/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Proposition 17.1 at `n = 4` over the current leaves.** Owners: C for `hback`, `hfwd` and
`hprod` (7b); A for `hfib`; B for `hDevWA`. -/
theorem prop171Gen_four_of_survivalLeaves
    (hback : CentredLimitSmoothNbhdStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfwd : CentredLimitCentreForwardSurvivalStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfib : CentredLimitFiberSurvivalStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  have hchart := centredLimitCentreChart_of_survival hback hfwd
  prop171Gen_four_of_fiveLeaves hchart hfib hprod (centredBaseKernelFloor_of_centreChart hchart)
    hDevWA

end RicciFlow.Bamler.Structure
