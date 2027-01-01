/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ForwardFlatChartsProof

/-! # Axiom check: the forward flat extension of the centred charts

`forwardFlatCharts_of_children` closes `ForwardFlatChartsStatement` over
`ForwardWindowShiStatement` and `ForwardWindowCompactnessStatement`; the slice, seed and
pseudolocality lemmas are unconditional.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_slice_le
#print axioms RicciFlow.Bamler.Structure.flatDefect_contDiffOn
#print axioms RicciFlow.Bamler.Structure.FlatWindowConverges.slice
#print axioms RicciFlow.Bamler.Structure.euclideanChartsConverge_of_slice
#print axioms RicciFlow.Bamler.Structure.forwardFlat_initialGeometry
#print axioms RicciFlow.Bamler.Structure.forwardFlat_curvature_bound
#print axioms RicciFlow.Bamler.Structure.forwardFlat_pseudolocality
#print axioms RicciFlow.Bamler.Structure.forwardFlatCharts_of_children
