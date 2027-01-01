/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof

/-! # Axiom check: the jet bounds of the centred coordinates (A2a, C1a)

`centredForwardJointJetBounds_of_L2` closes C1a over `CentredChartImageL2BoundStatement`;
`centredPastSliceJetBounds_of_children` closes A2a over that child and the sibling node
`ForwardFlatChartsStatement`. The smoothness clauses and the chart metric window are
unconditional.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.splittingStart_le_sub_hundred
#print axioms RicciFlow.Bamler.Structure.centredLinearAction_smooth_heat
#print axioms RicciFlow.Bamler.Structure.chartMetricFamily_eq_rowMetricCoord_shift
#print axioms RicciFlow.Bamler.Structure.flatWindow_chartMetric_window
#print axioms RicciFlow.Bamler.Structure.centredCoords_smooth_heat
#print axioms RicciFlow.Bamler.Structure.pastChartCoord_eventually_contDiffOn
#print axioms RicciFlow.Bamler.Structure.forwardChartCoord_eventually_contDiffOn
#print axioms RicciFlow.Bamler.Structure.centredWindowCoord_uniformlySmooth
#print axioms RicciFlow.Bamler.Structure.centredForwardJointJetBounds_of_L2
#print axioms RicciFlow.Bamler.Structure.centredPastSliceJetBounds_of_children
