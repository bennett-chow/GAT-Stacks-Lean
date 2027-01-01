/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatChartDistanceProof

/-! Axiom audit (Claude A): (β1a-1a) `FlatChartDistanceStatement` over its isometric-chart child
(`FlatChartDistanceProof.lean`), and the proved helper lemmas. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.flatChartDistance_of_children
#print axioms RicciFlow.Bamler.Structure.FlatChartDist.std_inner
#print axioms RicciFlow.Bamler.Structure.FlatChartDist.mfderiv_comp_symm
#print axioms RicciFlow.Bamler.Structure.FlatChartDist.edist_le_restrict
#print axioms RicciFlow.Bamler.Structure.FlatChartDist.le_restrict_euclidean
