/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftStepPrime

/-! # Axiom check J422: (NL-1′) and the fixed-step chain glue for (ii-a)

`sliceEDist_chain_fixedStep` (generic fixed-step chaining) is proved; (ii-a) and B1-iii are
closed over (NL-1′) `RegularStarBoxSliceLiftStepStatement'`, (T-a) (and (ii-b) for B1-iii).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.sliceEDist_chain_fixedStep
#print axioms RicciFlow.Bamler.Structure.regularStarBoxSliceLiftNear_of_children'
#print axioms RicciFlow.Bamler.Structure.regularStarBoxSliceLiftNear_of_stepPrime
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren'
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_sliceLiftStepPrime
