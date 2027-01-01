/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreForwardC1bcProof

/-! # Axiom check: the forward linear growth (C1b) and heat defect (C1c)

`centredForwardHeatDefect_of_jetBounds` closes `CentredForwardHeatDefectStatement` over
`CentredForwardJointJetBoundsStatement` (C1a); `centredForwardLinearGrowth_of_children` closes
`CentredForwardLinearGrowthStatement` over `CentredPolePStarLinearBoundStatement`
(`Lem_splitting_map_HE_control_beyond`) and `CentredChartWindowPStarLinearStatement`
(`Prop_Var_location_Ric_bound`, `Cor_P_sub_Pvar`). The generic helpers are unconditional.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.iteratedFDeriv_prodMk_slice_apply
#print axioms RicciFlow.Bamler.Structure.tendsto_jetLaplacian_sub_trace_of_filter
#print axioms RicciFlow.Bamler.Structure.centredForwardHeatDefect_of_jetBounds
#print axioms RicciFlow.Bamler.Structure.centredForwardLinearGrowth_of_children
