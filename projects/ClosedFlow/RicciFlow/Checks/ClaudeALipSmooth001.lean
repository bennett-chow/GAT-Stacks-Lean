/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeLipschitzSmoothingProof

/-! # Axiom check for the spacetime Lipschitz smoothing proof -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.metric_inner_sq_le
#print axioms RicciFlow.Bamler.Structure.funDerivNorm_le_of_abs_mvfderiv_le
#print axioms RicciFlow.Bamler.Structure.hasGradientTimeBoundsAt_sum_mul
#print axioms RicciFlow.Bamler.Structure.isLocallyBoundedSmooth_localFunctionClass
#print axioms RicciFlow.Bamler.Structure.exists_global_bounds_of_isCompact
#print axioms RicciFlow.Bamler.Structure.spacetimeLipschitzSmoothing_of_children
#print axioms RicciFlow.Bamler.Structure.HasGradientTimeBoundsAt.transfer
#print axioms RicciFlow.Bamler.Structure.spacetimeLocalLipschitzSmoothing_of_chart
#print axioms RicciFlow.Bamler.Structure.spacetimeBoundedBump_of_chart
#print axioms RicciFlow.Bamler.Structure.spacetimeLipschitzSmoothing_of_local
