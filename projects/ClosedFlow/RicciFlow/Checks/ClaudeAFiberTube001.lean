/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren

/-! Statement-freeze audit (Claude A): the children of `CentredLimitFiberTubeStatement`
(`CentredLimitFiberTubeChildren.lean`), the proved generic steps and the assembly. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms contMDiff_sliceManifold_of_charts
#print axioms exists_regularChart_of_sliceOpens_fiber
#check @SliceSplitIdentitiesStatement
#check @CentredLimitSliceFiberFloorStatement
#check @CentredLimitSliceComponentSurvivalStatement
#check @ParallelLevelTubeStatement
#check @RetractionProperLevelStatement
#print axioms centredLimitFiberTube_of_children
