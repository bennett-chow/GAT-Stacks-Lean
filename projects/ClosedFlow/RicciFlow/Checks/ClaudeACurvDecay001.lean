/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayProof

/-! # Axiom check: past curvature decay over two children

`centredPastCurvatureDecay_of_children` proves `CentredPastCurvatureDecayStatement`
(`Lem_improve_rrm_10`, TeX 7101–7144) from `CentredPastRadiusFloorStatement` (curvature radius
floor on the past balls, TeX 7111–7119 and 7136–7144) and `CentredPastFlatUnderFloorStatement`
(flatness under that floor, TeX 7102–7106 and 7128–7135).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredPastCurvatureDecay_of_children
