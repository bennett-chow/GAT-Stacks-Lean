/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxRoomLebesgueProof

/-! # Axiom check J476: (Ra-2) uniform room proved; (R-a) and B1-iii unconditional

(Ra-2) `RegularStarBoxRoomLebesgueStatement` is proved; with J452's
`regularStarBoxRebaseRoom_of_roomLebesgue` and `nashRowLimitCurvatureRadiusFloor'_of_roomLebesgue`
this closes (R-a) `RegularStarBoxRebaseRoomStatement` and B1-iii
`NashRowLimitCurvatureRadiusFloorStatement'`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.regularStarBoxRoomLebesgue
#print axioms RicciFlow.Bamler.Structure.regularStarBoxRebaseRoom
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_proved
