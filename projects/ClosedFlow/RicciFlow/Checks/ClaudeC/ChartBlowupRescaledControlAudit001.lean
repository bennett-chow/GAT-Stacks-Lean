/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledControlSmooth

/-! # Axiom check for the chart control of the rescaled densities

`chartBlowupRescaledMass` (M), `chartBlowupRescaledConcentration` (C) and the smoothness half
of (J) `eventually_contDiffOn_blowupRescaled` have no child. The frozen
`ChartBlowupRescaledControlStatement` is proved over the named children
`ChartBlowupRescaledJetBoundStatement` and `ChartBlowupRescaledEquationStatement` (hypotheses,
not axioms). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure RicciFlow.Analysis.Heat.ChartBlowupRescaled

#print axioms chartBlowupRescaledMass
#print axioms chartBlowupRescaledConcentration
#print axioms eventually_contDiffOn_blowupRescaled
#print axioms chartBlowupRescaledJet_of_jetBound
#print axioms chartBlowupRescaledControl_of_children
#print axioms chartBlowupRescaledControl_of_jetBound_equation
#print axioms chartKernelPointwiseGaussianU_of_rescaledChildren
#print axioms chartKernelPointwiseGaussianU_of_jetBound_equation
#print axioms setLIntegral_blowup_image
#print axioms setLIntegral_eq_chart_modelHaar
#print axioms chartDensity_mul_setLIntegral_modelHaar
#print axioms exists_chartDensity_near
#print axioms eventually_blowup_density_near
