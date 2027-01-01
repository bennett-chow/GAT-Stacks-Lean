/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseRowSlabIdentificationProof
import RicciFlow.Bamler.Structure.CentredBaseRowTransportChildren
import RicciFlow.Bamler.Structure.CentredRegularRicciTransportProof
import RicciFlow.Bamler.Structure.LimitRowChartTimesNontrivialProof
import RicciFlow.Bamler.Structure.Prop171FourFrontierV4

/-! # The base-change Ricci flatness, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the base change in the proof of Claim 17.8.
`centredLimitBaseChangeRicci_of_children` (`CentredLimitBaseChangeRicciChildren.lean`) takes K1
(the base-change flow isometry), K2 (the Ricci transport) and K3 (nontrivial chart times). All
three are now proved with no hypotheses: K1 over its children (b) `centredBaseRowSlabIdentification`
and (c) `centredBaseRowTransport` (`centredBaseChangeFlowIsometry_of_children`), K2
`centredRegularRicciTransport`, K3 `limitRowChartTimesNontrivial`. So `hbase` is closed, and
Proposition 17.1 at `n = 4` rests on five leaves. -/

set_option autoImplicit false

universe uE u

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **K1 (the base-change flow isometry), proved.** -/
theorem centredBaseChangeFlowIsometry : CentredBaseChangeFlowIsometryStatement.{u} E :=
  centredBaseChangeFlowIsometry_of_children centredBaseRowSlabIdentification
    centredBaseRowTransport

/-- **`hbase` (`CentredLimitBaseChangeRicciStatement`), proved with no hypotheses.** -/
theorem centredLimitBaseChangeRicci : CentredLimitBaseChangeRicciStatement.{u} E :=
  centredLimitBaseChangeRicci_of_children centredBaseChangeFlowIsometry
    centredRegularRicciTransport limitRowChartTimesNontrivial

/-- **Proposition 17.1 at `n = 4` over the five open leaves.** Owners: A for `hchart` and
`hfib`; C for `hprod` (7b); B for `hD` and `hDevWA`. -/
theorem prop171Gen_four_of_fiveLeaves
    (hchart : CentredLimitCentreChartStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfib : CentredLimitFiberSurvivalStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hD : CentredBaseKernelFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_openLeaves hchart centredLimitBaseChangeRicci hfib hprod hD hDevWA

end RicciFlow.Bamler.Structure
