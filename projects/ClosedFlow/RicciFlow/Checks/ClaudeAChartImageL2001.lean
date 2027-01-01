/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreChartImageL2Proof

/-! # Axiom check: the local `L²` bound of the centred coordinates on chart images

`eventually_volume_chartImage_le` is unconditional; `centredChartImageL2Bound_of_children`
closes `CentredChartImageL2BoundStatement` over `CentredPolePStarCoordBoundStatement`
(`Lem_splitting_map_HE_control_beyond`) and `CentredChartWindowPStarStatement`
(`Cor_P_sub_Pvar`(a)).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.eventually_volume_chartImage_le
#print axioms RicciFlow.Bamler.Structure.centredChartImageL2Bound_of_children
