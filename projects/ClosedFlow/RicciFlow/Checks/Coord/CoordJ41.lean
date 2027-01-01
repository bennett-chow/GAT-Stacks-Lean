/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardCompactnessGenProof

/-! # Axiom check J41: hLim-Gen child AA (forward compactness, dimension `n`)

`centredForwardCompactnessGen` proves `CentredForwardCompactnessStatementGen E n` for every `n`
(port of the dimension-four `centredForwardCompactness`); `centredSplitStaticLimitGen_of_asmCore`
is hLim-Gen child 1 with child AA discharged.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rowMetricCoord_hasDerivAt_boundGen
#print axioms RicciFlow.Bamler.Structure.centredRow_eventually_contDiffAtGen
#print axioms RicciFlow.Bamler.Structure.limitMetricCoord_contDiffAt_of_mem_targetGen
#print axioms RicciFlow.Bamler.Structure.centredForwardGen_C0
#print axioms RicciFlow.Bamler.Structure.centredForwardCompactnessGen
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticLimitGen_of_asmCore
