/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastSliceRigidityChildren

/-! # Check: the slice-rigidity fallback split for (S2)

Statements of `CentredPastSliceRigidityChildren.lean` and the axioms of its two closers.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @PastSliceTrajectory
#check @PastSliceTrajectoryEscapes
#check @PastSliceEscapeAt
#check @KernelSingularNull
#check @LimitNashNonposAt
#check @PastSliceSingularCodimFour
#check @PastSliceLocalTrajectoryStatement
#check @PastSliceTrajectoryUniqueStatement
#check @PastSliceMaximalTrajectoryStatement
#check @LimitRowNashNonposAtStatement
#check @LimitRowPastSliceCodimFourStatement
#check @LimitRowEscapeDensityOneStatement
#check @LimitRowNashEpsRegularityStatement
#check @LimitRowPastSliceRigidityStatement
#check @limitRowPastSliceRigidity_of_children
#check @centredPastTiedLines_of_rigidity

#print axioms limitRowPastSliceRigidity_of_children
#print axioms centredPastTiedLines_of_rigidity
