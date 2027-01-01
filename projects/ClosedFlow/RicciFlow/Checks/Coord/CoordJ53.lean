/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastWindowOfSliceGenProof

/-! # Axiom check J53: past window of the slice, dimension `n`

`pastWindowOfSliceGen` proves `PastWindowOfSliceStatementGen E n` (child 3 of
`CentredPastFlatChartsGenSplit.lean`) for every `n`; port of the dimension-four
`pastWindowOfSlice`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rowMetricCoord_refl_eq_chartMetricFamily_gen
#print axioms RicciFlow.Bamler.Structure.pastWindowGen_derivBound
#print axioms RicciFlow.Bamler.Structure.pastWindowGen_C0
#print axioms RicciFlow.Bamler.Structure.pastWindowOfSliceGen
