/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastRadiusFloorProof

/-! # Axiom check: the past curvature radius floor over two children

`centredPastRadiusFloor_of_children` proves `CentredPastRadiusFloorStatement`
(`Lem_improve_rrm_10`, TeX 7101–7144) from `CentredPastWindowCurvatureBoundStatement`
(curvature bound on the past cylinders, TeX 7102–7144) and
`RowRadiusFloorOfCurvatureBoundStatement` (generic: radius floor from a curvature bound).
-/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.centredPastRadiusFloor_of_children
#print axioms RicciFlow.Bamler.Structure.enlargedPastWindow_subset_regular
#print axioms RicciFlow.Bamler.Structure.centredPastRadiusFloor_of_children
