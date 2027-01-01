/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthChainProof
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthMetricProof
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthTransitionProof
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthAffineProof
import RicciFlow.Bamler.Structure.FlatKillingActionGrowthProof
import RicciFlow.Bamler.Structure.LocalMazurUlamProof

/-! # (β1a-2-i) over the shared flat-chart and local Mazur–Ulam route children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
The four new children of `FlatKillingFieldGrowthChildren.lean` are proved, (β1a-2-i-b) and
(β1a-2-i-c) over (β1a-1b) `LocalMazurUlamStatement`. So `FlatKillingFieldGrowthStatement` rests
only on the two route children of (β1a-1) shared with `FlatIsometricActionGeneratorChildren.lean`.
(β1a-1b) is proved in `LocalMazurUlamProof.lean`, so the statement rests on (β1a-1a)
`FlatChartDistanceStatement` alone.
-/

set_option autoImplicit false
universe u
namespace RicciFlow.Bamler.Structure

/-- **(β1a-2-i) over (β1a-1a) and (β1a-1b).** -/
theorem flatKillingFieldGrowth_of_routeChildren (hchart : FlatChartDistanceStatement.{u})
    (hMU : LocalMazurUlamStatement) : FlatKillingFieldGrowthStatement.{u} :=
  flatKillingFieldGrowth_of_children hchart (flatChartKillingAffine_of_localMazurUlam hMU)
    (flatChartTransitionNorm_of_localMazurUlam hMU) flatChartMetricNorm
    riemannianLocalLipschitzChain

/-- **(β1a-2) over (β1a-1a) and (β1a-1b).** -/
theorem flatKillingActionGrowth_of_routeChildren (hchart : FlatChartDistanceStatement.{u})
    (hMU : LocalMazurUlamStatement) : FlatKillingActionGrowthStatement.{u} :=
  flatKillingActionGrowth_of_children (flatKillingFieldGrowth_of_routeChildren hchart hMU)

/-- **(β1a-2-i) over (β1a-1a) alone**, with (β1a-1b) proved (`localMazurUlam`). -/
theorem flatKillingFieldGrowth_of_flatChartDistance (hchart : FlatChartDistanceStatement.{u}) :
    FlatKillingFieldGrowthStatement.{u} :=
  flatKillingFieldGrowth_of_routeChildren hchart localMazurUlam

/-- **(β1a-2) over (β1a-1a) alone.** -/
theorem flatKillingActionGrowth_of_flatChartDistance (hchart : FlatChartDistanceStatement.{u}) :
    FlatKillingActionGrowthStatement.{u} :=
  flatKillingActionGrowth_of_routeChildren hchart localMazurUlam

end RicciFlow.Bamler.Structure
