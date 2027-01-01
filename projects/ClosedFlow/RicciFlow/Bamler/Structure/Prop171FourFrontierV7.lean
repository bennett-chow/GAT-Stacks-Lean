/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV6
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalClosed
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalComponent

/-! # Proposition 17.1 at `n = 4`: the frontier after the centre forward survival

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1.
`prop171Gen_four_of_survivalLeaves` (`Prop171FourFrontierV6.lean`) takes Lane C's `hback`,
`hfwd`, `hprod`, Lane A's `hfib` and Lane B's `hDevWA`. Lane C's centre forward survival is
proved (`centredLimitCentreForwardSurvival`), and Lane C's component forward survival P2 rests
on 7a-4 alone (`centredLimitComponentForwardSurvival_of_floor`). Child 7a is assembled over
7a-1, 7a-2, 7a-3 and P2 (`centredLimitFiberSurvival_of_component`). So Proposition 17.1 at
`n = 4` rests on the seven leaves below. -/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Proposition 17.1 at `n = 4` over the current seven leaves.** Owners: C for `hback` and
`hprod` (7b); A for `htie` (7a-1), `hid` (7a-2), `htube` (7a-3), `hfloor` (7a-4); B for
`hDevWA`. -/
theorem prop171Gen_four_of_sevenLeaves
    (hback : CentredLimitSmoothNbhdStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (htie : CentredLimitSplitTieStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hid : CentredLimitTieIdentitiesStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (htube : CentredLimitFiberTubeStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfloor : CentredLimitFiberFloorLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_survivalLeaves hback centredLimitCentreForwardSurvival
    (centredLimitFiberSurvival_of_component htie hid htube
      (centredLimitComponentForwardSurvival_of_floor hfloor)) hprod hDevWA

end RicciFlow.Bamler.Structure
