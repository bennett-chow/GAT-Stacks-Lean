/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceStepRebaseProof

/-! # Axiom check J440: (S-1) rebase over the limit-level room cover (R-a)

The stage step `convergenceChart_eventually_rebase_of_robust` and the ball lemmas are proved;
(S-1) `RegularStarBoxSliceStepRebaseStatement` and B1-iii are closed over (R-a)
`RegularStarBoxRebaseRoomStatement` (and (S-2), (ii-b) for B1-iii).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.regularParabolicBall_time_abs_le
#print axioms RicciFlow.Bamler.Structure.regularSliceBall_mono
#print axioms RicciFlow.Bamler.Structure.convergenceChart_eventually_rebase_of_robust
#print axioms RicciFlow.Bamler.Structure.regularStarBoxSliceStepRebase_of_room
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_rebaseRoom
