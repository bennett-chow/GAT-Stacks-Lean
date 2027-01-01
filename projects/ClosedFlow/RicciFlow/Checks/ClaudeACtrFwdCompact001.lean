/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardCompactnessProof

/-! # Axiom check: forward compactness and identification in the charts of the limit

`centredForwardCompactness` proves `CentredForwardCompactnessStatement` (child 2 of
`centredForwardStaticExtension''_of_children`) from the Ricci flow equation,
`|Ric| ≤ n |Rm|`, the pseudolocality bounds, the forward-window `C¹` bound and the generic
interpolation lemma on convex bodies, applied on finitely many local boxes.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rowMetricCoord_hasDerivAt_bound
#print axioms RicciFlow.Bamler.Structure.centredRow_eventually_contDiffAt
#print axioms RicciFlow.Bamler.Structure.limitMetricCoord_contDiffAt_of_mem_target
#print axioms RicciFlow.Bamler.Structure.centredForward_C0
#print axioms RicciFlow.Bamler.Structure.centredForwardCompactness
