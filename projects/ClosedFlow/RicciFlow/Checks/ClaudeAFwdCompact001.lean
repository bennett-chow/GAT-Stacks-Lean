/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ForwardWindowCompactnessProof

/-! # Axiom check: compactness and identification on the fixed forward window

`forwardWindowCompactness` proves `ForwardWindowCompactnessStatement` (child 2 of
`forwardFlatCharts_of_children`) from the Ricci flow equation, `|Ric| ≤ n |Rm|`, the
pseudolocality bounds and a generic interpolation lemma on convex bodies.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Calculus.norm_fderiv_apply_le_of_convex
#print axioms RicciFlow.Analysis.Calculus.norm_fderiv_le_of_convex_ball
#print axioms RicciFlow.Analysis.Calculus.eventually_norm_iteratedFDeriv_le_of_convex
#print axioms RicciFlow.Bamler.Structure.abs_ricciTensor_le_curvatureNorm
#print axioms RicciFlow.Bamler.Structure.rowMetricCoord_refl_hasDerivAt_bound
#print axioms RicciFlow.Bamler.Structure.abs_sub_le_of_hasDerivAt_split
#print axioms RicciFlow.Bamler.Structure.forwardWindow_C0
#print axioms RicciFlow.Bamler.Structure.forwardWindowCompactness
