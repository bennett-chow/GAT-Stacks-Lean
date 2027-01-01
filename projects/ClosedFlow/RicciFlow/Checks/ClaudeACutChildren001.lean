/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren

/-! # Axiom check for the children of Claim 15.65's moving worldline/Fubini step -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.one_le_mul_measureReal_of_deriv_bound
#print axioms RicciFlow.Bamler.Structure.exists_local_deriv_bound_survivalPoint
#print axioms RicciFlow.Bamler.Structure.thm1560WorldlineCutoffFTC
#print axioms RicciFlow.Bamler.Structure.IsSmoothWithGradientTimeBounds.continuous
#print axioms RicciFlow.Bamler.Structure.thm1560_continuousAt_kernel_regular
#print axioms RicciFlow.Bamler.Structure.thm1560CutoffSupportMovingOpen
#print axioms RicciFlow.Bamler.Structure.thm1560CutoffGraphMeasurable
#print axioms RicciFlow.Bamler.Structure.tsum_chart_volume_le_sliceVolume_of_isOpen
#print axioms RicciFlow.Bamler.Structure.thm1560SurvivalSliceVolume
#print axioms RicciFlow.Bamler.Structure.thm1560CutoffTransportMoving_closed
