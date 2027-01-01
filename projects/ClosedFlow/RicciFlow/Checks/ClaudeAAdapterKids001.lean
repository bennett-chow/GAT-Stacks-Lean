/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren

/-! Statement-freeze audit (Claude A): the `LimitRow` adapter and the children of
`CentredPastEnlargedRadiusFloorStatement` and `CentredPastEnlargedFlatUnderFloorStatement`
(`CentredPastFlatLimitAdapterChildren.lean`), and both assemblies. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @CentredPastRows
#check @CentredPastRows.limitRow
#check @CentredLimitPointsConverge
#check @CentredPoleForwardEntropyStatement
#check @LimitRowSubseqSlabLimitStatement
#check @CentredLimitCentreClaimStatement
#check @CentredLimitPastSplittingStatement
#check @CentredLimitPastRicciFlatStatement
#check @TwoSplitRicciFlatFlatnessStatement
#check @CentredLimitFlatComponentStatement
#check @LimitRowWorldlineTransportStatement
#check @CentredLimitBallCaptureStatement
#check @centredPastEnlargedRadiusFloor_of_children
#check @centredPastEnlargedFlatUnderFloor_of_children
#print axioms centredPastEnlargedRadiusFloor_of_children
#print axioms centredPastEnlargedFlatUnderFloor_of_children
