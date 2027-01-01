/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevLocalRigidityChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevPrimeFilled

/-! # The hDev glue child, proved

`weakBckwdsDevGlue` proves `WeakBckwdsDevGlueStatement` with no hypotheses, from
`weakBckwdsDevGlue_of_localRigidity` and the proved local rigidity `weakBckwdsDevLocalRigidity`.

`weakBckwdsFlatDevelopmentWA_of_open'` then states the flat-development child `hDev`
(Bamler III arXiv:2009.03243v2, `Lem_weak_bckwds_pseudo`) over its four remaining open children:
the three no-expansion children (curvature, capture, far limit) and the charts-develop child.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **The `hDev` glue child**, proved. -/
theorem weakBckwdsDevGlue : WeakBckwdsDevGlueStatement.{u} :=
  weakBckwdsDevGlue_of_localRigidity weakBckwdsDevLocalRigidity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hDev` over its four open children** (far point, sector openness and glue filled). -/
theorem weakBckwdsFlatDevelopmentWA_of_open'
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_open ha hb hd h3 weakBckwdsDevGlue

end RicciFlow.Bamler.Structure
