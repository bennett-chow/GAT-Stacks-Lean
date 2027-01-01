/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreUnscathedProof
import RicciFlow.Bamler.Structure.CentredLimitCentreDimProof

/-! # `hchart` over Lane C's two survival statements

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7112–7120. The centre chart
(`CentredLimitCentreChartStatement`) is proved over its two children, `CentreUnscathed` and
`CentreDim` (`centredLimitCentreChart_of_children`). `CentreDim` is proved
(`centredLimitCentreDim`), and `CentreUnscathed` is proved over Lane C's backward
`CentredLimitSmoothNbhdStatement` and centre forward survival
`CentredLimitCentreForwardSurvivalStatement` (`centredLimitCentreUnscathed_of_survival`). So
`hchart` rests on those two Lane C statements alone. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hchart` over Lane C's backward and centre-forward survival.** -/
theorem centredLimitCentreChart_of_survival
    (hback : CentredLimitSmoothNbhdStatement.{u} E)
    (hfwd : CentredLimitCentreForwardSurvivalStatement.{u} E) :
    CentredLimitCentreChartStatement.{u} E :=
  centredLimitCentreChart_of_children (centredLimitCentreUnscathed_of_survival hback hfwd)
    centredLimitCentreDim

end RicciFlow.Bamler.Structure
