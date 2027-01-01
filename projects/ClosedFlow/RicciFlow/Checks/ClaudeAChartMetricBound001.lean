/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricBound

/-! Axiom audit (Claude A): the Shi-type chart metric child of
`Thm_limit_from_strong_splitting`, over the uniform-ball and Hamilton coordinate children
and the pinned terminal-ball Shi estimate. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.ricciFlowChartMetricFamilyBound_of_children
#print axioms RicciFlow.Bamler.Structure.chartMetricFamilyBound_of_children
#print axioms RicciFlow.Bamler.Structure.chartMetricFamily_contDiffAt
#print axioms RicciFlow.Bamler.Structure.chartMetricFamily_smul_smul
#print axioms RicciFlow.Bamler.Structure.exp_mul_le_of_abs_deriv_le
#print axioms RicciFlow.Geometry.Flow.IsRicciFlowOn.curvature_derivatives_on_terminal_ball
