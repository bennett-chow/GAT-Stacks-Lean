/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupCompactness

/-! # Axiom check for the blow-up compactness step (A1)

`chartBlowupCompactness_of_rescaledControl` proves `ChartBlowupCompactnessStatement` over the
named child `ChartBlowupRescaledControlStatement` (a hypothesis, not an axiom). The Euclidean
analysis `exists_concentratingHeatLimit_of_rescaled` and the slab bound have no child. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.chartBlowupCompactness_of_rescaledControl
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.exists_concentratingHeatLimit_of_rescaled
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.slab_bound_of_heat
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.setLIntegral_ofReal_le_add
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.exists_ofReal_mul_le
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.exists_cylinder_index
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.laplacian_eq_sum_fderiv_fderiv
