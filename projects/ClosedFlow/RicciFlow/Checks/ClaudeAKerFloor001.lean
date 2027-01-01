/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartKernelFloorProof

/-! # Axiom check: the centred chart kernel floor

`centredChartKernelFloor_of_children` closes `CentredChartKernelFloorStatement` over
`CentredChartPoleMassStatement` (Bamler I `Prop_Var_location_Ric_bound`) and
`CentredChartKernelHarnackStatement` (local parabolic Harnack on the flat window).
The arithmetic helper `splittingStart_le_sub_one` is unconditional.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.splittingStart_le_sub_one
#print axioms RicciFlow.Bamler.Structure.centredChartKernelFloor_of_children
