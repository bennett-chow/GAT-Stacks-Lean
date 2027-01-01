/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevPrimeChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPointClosed
import RicciFlow.Bamler.Structure.WeakBckwdsDevSectorOpenProof

/-! # hDev over its five remaining open children

`weakBckwdsFlatDevelopmentWA_of_open` closes the flat-development child `hDev`
(`WeakBckwdsFlatDevelopmentWAStatement E`, Bamler III arXiv:2009.03243v2,
`Lem_weak_bckwds_pseudo`, l.7183–7298) over the primed closure
`weakBckwdsFlatDevelopmentWA_of_children''` with Lane C's proved far-point child
`weakBckwdsDevFarPoint` and sector-openness child `weakBckwdsDevSectorOpen` filled in.

The remaining binders are the three no-expansion children (curvature, capture, far limit),
the charts-develop child and the glue child.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hDev` over its five open children** (far point and sector openness filled). -/
theorem weakBckwdsFlatDevelopmentWA_of_open
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E)
    (h4 : WeakBckwdsDevGlueStatement.{u}) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_children'' weakBckwdsDevFarPoint ha hb hd h3 h4
    weakBckwdsDevSectorOpen

end RicciFlow.Bamler.Structure
