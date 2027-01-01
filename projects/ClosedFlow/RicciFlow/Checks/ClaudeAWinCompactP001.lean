/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildrenPrime
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradWindowProof
import RicciFlow.Bamler.Structure.LimitRowWindowTiedCompactnessProof

/-! Axiom audit (Claude A): the primed window children (G′), (B′) of (W), the primed closers of
(W) and (S1′), and leaf (b) of (S2′) over (G′) (`CentredPastWindowTiedLimitChildrenPrime.lean`). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredPastWindowPointwise_of_children'
#print axioms RicciFlow.Bamler.Structure.centredPastWindowTiedLimit_of_children'
#print axioms RicciFlow.Bamler.Structure.centredPastTiedLimit'_of_windowChildren'
#print axioms RicciFlow.Bamler.Structure.CentredLimitPointsConverge.congr_index
#print axioms RicciFlow.Bamler.Structure.limitRowTiedSplittingLines_of_children'
#print axioms RicciFlow.Bamler.Structure.centredPastTiedLines'_of_children''
#print axioms RicciFlow.Bamler.Structure.limitRowHeatChartJetWindow
#print axioms RicciFlow.Bamler.Structure.lrwtk_C0
#print axioms RicciFlow.Bamler.Structure.lrwtk_equicont
#print axioms RicciFlow.Bamler.Structure.limitRowWindowTiedCompactness'_of_children
