/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NearlyFlatExpChartsProof

/-! # Axiom check: exponential charts of nearly flat slices

`nearlyFlatExpCharts` proves `NearlyFlatExpChartsStatement` (child 2 of
`CentredPastFlatDevelopingChartsProof.lean`): the intrinsic framed exponential charts of the
closed slices are smooth, centred, `1`-Lipschitz from `0`, and the slice metrics converge
smoothly to the Euclidean metric when `|∇^m Rm| → 0` on the balls `B(pᵢ, R)`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.NearlyFlatExp.opNorm_le_of_symm_diag
#print axioms RicciFlow.Bamler.Structure.NearlyFlatExp.intrinsicFrameMetric_sub_innerSL_le
#print axioms RicciFlow.Bamler.Structure.NearlyFlatExp.chart_iteratedFDeriv_le
#print axioms RicciFlow.Bamler.Structure.NearlyFlatExp.pointedFrameMetric_flat
#print axioms RicciFlow.Bamler.Structure.nearlyFlatExpCharts
