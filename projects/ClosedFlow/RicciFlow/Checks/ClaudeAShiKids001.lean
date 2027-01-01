/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBoundProof
import RicciFlow.Bamler.Structure.CentredShiChildrenProof

/-! Axiom audit (Claude A): the jet bound for curvature derivatives over its children, and the
past ball capture over the generic capture child. -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Heat.HamiltonChart.curvDerivNorm_le_chartCurv
#print axioms RicciFlow.Analysis.Heat.HamiltonChart.chartCurvDerivJetBound_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastChartBall_of_capture
