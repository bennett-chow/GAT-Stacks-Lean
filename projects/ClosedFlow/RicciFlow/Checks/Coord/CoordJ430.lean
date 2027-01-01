/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftStepPrimeSplit

/-! # Axiom check J430: (NL-1′) split into (S-1) rebase and (S-2) one-box exit

`regularSliceBall_trans` and (T-a) `regularStarBoxTubeLadder` are proved; (NL-1′) and B1-iii are
closed over (S-1) `RegularStarBoxSliceStepRebaseStatement`, (S-2)
`RegularStarBoxSliceStepExitStatement` (and (ii-b) for B1-iii).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.regularSliceBall_trans
#print axioms RicciFlow.Bamler.Structure.regularStarBoxSliceLiftStepPrime_of_children
#print axioms RicciFlow.Bamler.Structure.regularStarBoxTubeLadder
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren
