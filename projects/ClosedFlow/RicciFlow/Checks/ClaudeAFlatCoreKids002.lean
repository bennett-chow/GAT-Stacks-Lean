/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitCoreChildren

/-! # Check: the shared past flat-limit core children and both assemblies

`centredPastWindowCurvatureBound_of_children` closes `CentredPastWindowCurvatureBoundStatement`
over Prop 16.1 and child 1; `centredPastSmallCurvatureUnderFloor_of_children` closes
`CentredPastSmallCurvatureUnderFloorStatement` over Prop 16.1 and children 1, 2 and 3.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @CentredPastEnlargedRadiusFloorStatement
#check @CentredPastEnlargedFlatUnderFloorStatement
#check @RowBackwardBallInPastBallStatement
#check @EpsRegCodimTwoDomainStatement
#check @centredPastWindowCurvatureBound_of_children
#check @centredPastSmallCurvatureUnderFloor_of_children
#print axioms sqrt_normSq_rm_le_of_le_curvatureRadius
#print axioms centredPastWindowCurvatureBound_of_children
#print axioms centredPastSmallCurvatureUnderFloor_of_children
