/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.HeatHessianSubsolution

/-! # Axiom check for `RicciFlow.Analysis.Heat.HeatHessianSubsolution` -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Heat.contMDiff_slice_of_contMDiffOn
#print axioms RicciFlow.Analysis.Heat.isHeatOn_closed_of_hasDerivWithinAt
#print axioms RicciFlow.Analysis.Heat.heatHessianSubsolution_of_evolution
#print axioms RicciFlow.Analysis.Heat.heatHessianSubsolution_of_identity
