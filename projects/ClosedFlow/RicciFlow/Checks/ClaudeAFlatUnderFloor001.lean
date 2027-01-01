/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatUnderFloorProof

/-! # Axiom check: flatness under a past radius floor over three children

`centredPastFlatUnderFloor_of_children` proves `CentredPastFlatUnderFloorStatement`
(`Lem_improve_rrm_10`, TeX 7102–7135) from `CentredPastSmallCurvatureUnderFloorStatement`
(Bamler core: `|Rm| → 0` on backward parabolic balls), `RowBackwardShiBoundStatement`
(generic Shi bounds) and `RowCurvatureInterpolationStatement` (generic interpolation).
-/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.CentredPastSmallCurvatureUnderFloorStatement
#check @RicciFlow.Bamler.Structure.RowBackwardShiBoundStatement
#check @RicciFlow.Bamler.Structure.RowCurvatureInterpolationStatement
#check @RicciFlow.Bamler.Structure.centredPastFlatUnderFloor_of_children
#print axioms RicciFlow.Bamler.Structure.pastShiWindow_subset_regular
#print axioms RicciFlow.Bamler.Structure.centredPastFlatUnderFloor_of_children
