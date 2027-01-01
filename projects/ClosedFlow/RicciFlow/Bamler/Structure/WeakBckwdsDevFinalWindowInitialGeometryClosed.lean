/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowSliceChartProof
import RicciFlow.Bamler.Structure.RicciFlowPointwiseMetricDriftProof

/-! # Child 4a-IG, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294. `WeakBckwdsDevFinalWindowInitialGeometryStatement` follows from IG1a
(`weakBckwdsDevFinalWindowSliceChart`) and IG1b (`ricciFlowPointwiseMetricDrift`) through
`weakBckwdsDevFinalWindowInitialGeometry_of_sliceChart_drift`; IG2 is proved. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 4a-IG, proved** with no hypotheses. -/
theorem weakBckwdsDevFinalWindowInitialGeometry :
    WeakBckwdsDevFinalWindowInitialGeometryStatement.{u} E :=
  weakBckwdsDevFinalWindowInitialGeometry_of_sliceChart_drift
    weakBckwdsDevFinalWindowSliceChart ricciFlowPointwiseMetricDrift

end RicciFlow.Bamler.Structure
