/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitCurrentLeavesV2
import RicciFlow.Bamler.Structure.LimitRowSubseqSlabLimitProof
import RicciFlow.Bamler.Structure.CentredLimitCentreClaimProof
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren
import RicciFlow.Bamler.Structure.CentredBaseEntropyProof
import RicciFlow.Bamler.Structure.CentredBaseRowStaticProof
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren

/-! # `hLim` over the currently open leaves, version 3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.
Same assembly as `centredSplitStaticEntropyLimit_of_currentLeaves_v2`
(`CentredSplitStaticEntropyLimitCurrentLeavesV2.lean`), with the adapter children discharged
by the committed proofs and assemblies:

* adapter child 2 (`LimitRowSubseqSlabLimitStatement`) by `limitRowSubseqSlabLimit`
  (`LimitRowSubseqSlabLimitProof.lean`);
* adapter child 3 (`CentredLimitCentreClaimStatement`) by
  `centredLimitCentreClaim_of_children` (`CentredLimitCentreClaimProof.lean`);
* adapter child 5 (`CentredLimitPastRicciFlatStatement`) by
  `centredLimitPastRicciFlat_of_children_closed` (`CentredLimitFlatComponentChildren.lean`),
  with T2a by `centredBaseEntropy` (`CentredBaseEntropyProof.lean`) and T2b by
  `centredBaseRowStatic` (`CentredBaseRowStaticProof.lean`);
* adapter child 7 (`CentredLimitFlatComponentStatement`) by
  `centredLimitFlatComponent_of_children` (same file); Prop 16.1 reaches child 7b through the
  target's binder, discharged in the V2 chain by `epsRegCodimTwoDomain`;
* adapter child 8 (`LimitRowWorldlineTransportStatement`) by
  `limitRowWorldlineTransport_of_children` (`LimitRowWorldlineTransportChildren.lean`).

## Open leaves (the only hypotheses)

* `CentredLimitCentreSubconvergeStatement` (child 1 of adapter 3; A);
* `CentredLimitCentreChartStatement` (child 2 of adapter 3; A);
* `CentredLimitBaseChangeRicciStatement` (T2c; A);
* `CentredLimitFiberSurvivalStatement` (7a; A);
* `CentredLimitFlatProductComponentStatement` (7b; A);
* `LimitRowImageWorldlineCloseStatement` (child of adapter 8; A);
* `CentredLimitBallCaptureStatement` (adapter child 9; C);
* `CentredBaseKernelFloorStatement` (`hD`; B);
* `WeakBckwdsFlatDevelopmentWAStatement` (`hDevWA`; B).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, Nash-transfer or `hBoot` binder appears.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hLim` over the currently open leaves, version 3**, every dimension of `E`. -/
theorem centredSplitStaticEntropyLimit_of_currentLeaves_v3
    (hsub : CentredLimitCentreSubconvergeStatement.{u} E)
    (hchart : CentredLimitCentreChartStatement.{u} E)
    (hbase : CentredLimitBaseChangeRicciStatement.{u} E)
    (hfib : CentredLimitFiberSurvivalStatement.{u} E)
    (hprod : CentredLimitFlatProductComponentStatement.{u} E)
    (hW : LimitRowImageWorldlineCloseStatement.{u} E)
    (hcap : CentredLimitBallCaptureStatement.{u} E)
    (hD : CentredBaseKernelFloorStatement.{u} E)
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E := by
  have hcpt : LimitRowSubseqSlabLimitStatement.{u} E := limitRowSubseqSlabLimit
  have hclaim : CentredLimitCentreClaimStatement.{u} E :=
    centredLimitCentreClaim_of_children hsub hchart
  have hbent : CentredBaseEntropyStatement.{u} E := centredBaseEntropy
  have hbstat : CentredBaseRowStaticStatement.{u} E := centredBaseRowStatic
  have hric : CentredLimitPastRicciFlatStatement.{u} E :=
    centredLimitPastRicciFlat_of_children_closed hcpt hclaim hbent hbstat hbase
  have hcomp : CentredLimitFlatComponentStatement.{u} E :=
    centredLimitFlatComponent_of_children hfib hprod
  have hwl : LimitRowWorldlineTransportStatement.{u} E :=
    limitRowWorldlineTransport_of_children hW
  exact centredSplitStaticEntropyLimit_of_currentLeaves_v2 hcpt hclaim hD hric hcomp hwl hcap
    hDevWA

/-- **`hLim` at `n = 4` over the currently open leaves, version 3**, in the form consumed by
`Cor172ChainBootClosed.lean`. -/
theorem centredSplitStaticEntropyLimit_four_of_currentLeaves_v3
    (hsub : CentredLimitCentreSubconvergeStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hchart : CentredLimitCentreChartStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hbase : CentredLimitBaseChangeRicciStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfib : CentredLimitFiberSurvivalStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hW : LimitRowImageWorldlineCloseStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcap : CentredLimitBallCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hD : CentredBaseKernelFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_of_currentLeaves_v3 hsub hchart hbase hfib hprod hW hcap hD
    hDevWA

end RicciFlow.Bamler.Structure
