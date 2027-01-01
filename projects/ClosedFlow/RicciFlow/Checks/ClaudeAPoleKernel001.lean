/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitPoleKernelBoundProof

/-! Axiom audit (Claude A): child (α1) `CentredLimitPoleKernelBoundStatement` of
`CentredChartFamilyPStarRadiusStatement`, Bamler III arXiv:2009.03243v2 `Lem_conv_P_star`. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.centredLimitPoleKernelBound
#print axioms RicciFlow.Bamler.Structure.centredLimitPoleKernelBound
#check @RicciFlow.Bamler.Structure.kernelProbability_wassersteinOnePrimal_bounded_of_isCompact
#print axioms RicciFlow.Bamler.Structure.kernelProbability_wassersteinOnePrimal_bounded_of_isCompact
#check @RicciFlow.Bamler.Structure.centredLimitPole_time_floor
#print axioms RicciFlow.Bamler.Structure.centredLimitPole_time_floor
