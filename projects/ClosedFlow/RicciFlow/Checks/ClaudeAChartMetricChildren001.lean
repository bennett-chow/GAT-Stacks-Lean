/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricChildren

/-! # Axiom audit for the chart metric children -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.exp_mul_le_of_abs_derivWithin_le
#print axioms RicciFlow.Bamler.Structure.chartMetric_eventually_lower
#print axioms RicciFlow.Bamler.Structure.riemannianClosedBallOf_euclideanMetric
#print axioms RicciFlow.Bamler.Structure.chartMetricUniformBall
#print axioms RicciFlow.Bamler.Structure.exists_nonneg_bound_le
#print axioms RicciFlow.Bamler.Structure.norm_iteratedFDeriv_apply_le
#print axioms RicciFlow.Bamler.Structure.chartMetric_norm_iteratedFDeriv_comp_clm_le
#print axioms RicciFlow.Bamler.Structure.chartMetricTensorFamily_contDiffAt
#print axioms RicciFlow.Bamler.Structure.hamiltonChartMetricDerivative_of_tensor
#print axioms RicciFlow.Bamler.Structure.ricciFlowChartMetricFamilyBound_of_tensor
