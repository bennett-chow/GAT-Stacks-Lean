/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvatureFormulas

/-! # Axiom audit for the chart curvature formulas -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Heat.ChartCurvature.chartScalarJetFormula_of_taylor
#print axioms RicciFlow.Analysis.Heat.ChartCurvature.contDiffOn_scalarJetFormula
#print axioms RicciFlow.Analysis.Heat.ChartCurvature.chartScalarJetFormulaOn
#print axioms RicciFlow.Analysis.Heat.ChartCurvature.chartScalarUniformlySmoothLocal
#print axioms RicciFlow.Analysis.Heat.ChartCurvature.contDiffOn_ricciJetFormula
#print axioms RicciFlow.Analysis.Heat.ChartCurvature.ricciTensor_pull_eq_ricciJetFormula
#print axioms RicciFlow.Analysis.Heat.ChartCurvature.hasDerivAt_chartMetricTensorFamily
#print axioms RicciFlow.Analysis.Heat.ChartCurvature.hamiltonChartMetricTensor_of_children
