/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplitProof

/-! # Axiom check: the flat core of `Lem_improve_rrm_10` over its three children

`centredFlatCore_of_children` closes `CentredFlatCoreStatement` over
`CentredPastFlatChartsStatement`, `ForwardFlatChartsStatement` and
`CentredForwardCoordinatesStatement`; the rotation and transport lemmas are unconditional.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.exists_rotation_lastTwo
#print axioms RicciFlow.Bamler.Structure.mfderiv_comp_isometry_apply
#print axioms RicciFlow.Bamler.Structure.CentredChartsRegular.rotate
#print axioms RicciFlow.Bamler.Structure.FlatWindowConverges.rotate
#print axioms RicciFlow.Bamler.Structure.euclideanChartsConverge_rotate
#print axioms RicciFlow.Bamler.Structure.splitCoordinatesConverge_rotate
#print axioms RicciFlow.Bamler.Structure.centredFlatCore_of_children
