/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit

/-! # Axiom check J52: past curvature decay in dimension `n`, split

`centredPastCurvatureDecayGen_of_children` closes `CentredPastCurvatureDecayStatementGen E n`
over six named dimension-`n` children (`CentredPastCurvatureDecayGenSplit.lean`); the row
adapter, the flatness step and the subsequence core are proved.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastInvGe
#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastStartAdd
#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastStartLt
#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastSlab
#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastPoleSource_slab
#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastLimitRow_tolerance
#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastLimitRow_tolerance_tendsto
#print axioms RicciFlow.Bamler.Structure.CentredSplitRowsGen.pastLimitRow_shiftStart
#print axioms RicciFlow.Bamler.Structure.centredLimit_pastFlatGen
#print axioms RicciFlow.Bamler.Structure.centredLimit_subseqGen
#print axioms RicciFlow.Bamler.Structure.centredPastCurvatureDecayGen_of_children
