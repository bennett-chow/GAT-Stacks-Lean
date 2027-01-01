/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartPoleMassProof

/-! # Axiom check: the pole mass in the unit chart ball

`centredChartPoleMass` proves `CentredChartPoleMassStatement` (Bamler I
`Prop_Var_location_Ric_bound`, used in Bamler III `Lem_improve_rrm_10`) outright, from the
kernel location bound `conjugateKernelMeasure_edistBall_ge` and the chart area inequality
`setLIntegral_image_le_of_pullback_le`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.conjugateKernelMeasure_edistBall_ge
#print axioms RicciFlow.Bamler.Structure.setLIntegral_image_le_of_pullback_le
#print axioms RicciFlow.Bamler.Structure.poleMass_threshold
#print axioms RicciFlow.Bamler.Structure.centredChartPoleMass
