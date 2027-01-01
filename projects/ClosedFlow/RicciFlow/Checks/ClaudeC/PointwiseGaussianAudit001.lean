/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianMain

/-! # Audit: pointwise Gaussian asymptotics over the blow-up compactness child

Axiom closure of the headline `chartKernelPointwiseGaussian_of_children` (and its
universe-polymorphic form) and of the proved pieces. The child `ChartBlowupCompactnessStatement`
is a hypothesis of the headline, not an axiom.
-/

open RicciFlow.Bamler.Structure

#print axioms chartKernelPointwiseGaussian_of_children
#print axioms chartKernelPointwiseGaussianU_of_children
#print axioms chartBlowupDistance
#print axioms chartBlowupGaussianConvergence_of_compactness
#print axioms chartKernelRescaledGaussian_of_children
#print axioms chartKernelPointwiseGaussian_of_rescaled
#print axioms exists_blowupIsometry
#print axioms exists_chartRegion_upper
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.IsConcentratingHeatLimit.eq_heatKernel
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.tendsto_diracProba_of_concentrate
#print axioms RicciFlow.Analysis.Heat.ChartBlowup.heatKernel_one_eq
#print axioms RicciFlow.Analysis.Heat.BlowUp.riemannianEDistOf_le_of_chart_segment
#print axioms RicciFlow.Analysis.Heat.BlowUp.eventually_sq_mul_toBilin_le
