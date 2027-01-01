/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartJetComparisonProof

/-! # Axiom check: the chart jet comparison on regular rows

`centredSplittingChartL2Decay_of_children'` closes `CentredSplittingChartL2DecayStatement` over
`CentredChartKernelFloorStatement` and the primed child `CentredChartJetComparisonStatement'`,
which `centredChartJetComparison'` proves outright from the pointwise comparison
`chartJetComparison_pointwise` and the window bounds `eventually_flat_jet_bounds`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Calculus.euclideanSpace_eq_sum_single
#print axioms RicciFlow.Analysis.Calculus.norm_multilinear_le_sum_abs_single
#print axioms RicciFlow.Bamler.Structure.centredSplittingChartL2Decay_of_children'
#print axioms RicciFlow.Bamler.Structure.sum_vecMul_mulVec_inv
#print axioms RicciFlow.Bamler.Structure.chartJetComparison_pointwise
#print axioms RicciFlow.Bamler.Structure.rowMetricCoord_refl_eq
#print axioms RicciFlow.Bamler.Structure.eventually_flat_jet_bounds
#print axioms RicciFlow.Bamler.Structure.centredChartJetComparison'
