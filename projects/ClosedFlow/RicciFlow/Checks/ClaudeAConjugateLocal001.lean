/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundConjugateLocal

/-! # Axiom check for the conjugate parabolic chart bound over the localized scalar child -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Heat.ParabolicInterior.EventuallyUniformlySmoothOn.mono
#print axioms
  RicciFlow.Analysis.Heat.ParabolicInterior.parabolicInteriorChartBoundConjugate_of_children'
#print axioms RicciFlow.Analysis.Heat.ParabolicInterior.EventuallyUniformlySmoothOnVec.comp
#print axioms RicciFlow.Analysis.Heat.ParabolicInterior.bilin_eq_sum_basisFun
#print axioms RicciFlow.Analysis.Heat.ParabolicInterior.properSpace_metricJet2
#print axioms
  RicciFlow.Analysis.Heat.ParabolicInterior.chartScalarUniformlySmoothLocal_of_jetFormula
#print axioms
  RicciFlow.Analysis.Heat.ParabolicInterior.parabolicInteriorChartBoundConjugate_of_jetFormula
