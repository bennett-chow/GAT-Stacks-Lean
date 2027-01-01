/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreKidsProof

/-! # Axiom check: the children of the past flat charts and of the forward coordinates

`centredPastFlatCharts_of_children` closes `CentredPastFlatChartsStatement` over
`CentredPastFlatLimitChartsStatement` and `CentredPastLinearCoordinatesStatement`;
`centredForwardCoordinates_of_limit` closes `CentredForwardCoordinatesStatement` over
`CentredForwardCoordinateLimitStatement`. The other theorems are unconditional.
-/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness in
#print axioms cylinderOperator_paraboloidBarrier
open RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness in
#print axioms le_zero_of_heatSubsolution_of_growth
open RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness in
#print axioms eq_inner_of_isLinearGrowthHeatSolution
#print axioms RicciFlow.Bamler.Structure.CentredChartsRegular.subseq
#print axioms RicciFlow.Bamler.Structure.FlatWindowConverges.subseq
#print axioms RicciFlow.Bamler.Structure.LinearCoordinatesConverge.subseq
#print axioms RicciFlow.Bamler.Structure.LinearCoordinatesConverge.of_forall_subseq
#print axioms RicciFlow.Bamler.Structure.centredPastFlatCharts_of_children
#print axioms RicciFlow.Bamler.Structure.centredForwardCoordinates_of_limit
