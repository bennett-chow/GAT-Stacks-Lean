/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxRebaseRoomSplit

/-! # Axiom check J452: (R-a) rebase room cover over (ii-b) and three new children

(R-a) `RegularStarBoxRebaseRoomStatement`, (S-1) and B1-iii are closed over (ii-b),
(Ra-2) `RegularStarBoxRoomLebesgueStatement` (and (X) for B1-iii); (Ra-3a)
`RegularChartSliceNearStatement` and (Ra-3b) `RegularChartRoomPersistenceStatement` are proved.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.regularStarBoxRebaseRoom_of_children
#print axioms RicciFlow.Bamler.Structure.regularStarBoxRebaseRoom_of_lebesgue_persistence
#print axioms RicciFlow.Bamler.Structure.regularStarBoxRebaseRoom_of_lebesgue
#print axioms RicciFlow.Bamler.Structure.regularStarBoxSliceStepRebase_of_roomChildren
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_roomChildren_exitChild
#print axioms
  RicciFlow.Bamler.Structure.regularChart_eventually_riemannianEDistOf_lt_of_mem_nhds
#print axioms RicciFlow.Bamler.Structure.regularChartSliceNear
#print axioms RicciFlow.Bamler.Structure.regularChartRoomPersistence
#print axioms RicciFlow.Bamler.Structure.regularStarBoxRebaseRoom_of_roomLebesgue
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_rebaseRoomAlone
#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_of_roomLebesgue
