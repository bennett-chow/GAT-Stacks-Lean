/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChart

/-! # Check: the general-`n` slice metric and potential glue children

Axiom closure of `rowSliceGlueMetricGen_of_regularChart` and
`rowSliceGluePotentialGen_of_children` (`RowSliceGenGlueMetricChart.lean`,
`RowSliceGenGluePotentialChart.lean`), and of their proved helpers.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rowSliceGlueMetricGen_of_regularChart
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialGen_of_children
#print axioms RicciFlow.Bamler.Structure.contMDiff_sliceLimitDensityGen
#print axioms RicciFlow.Bamler.Structure.contMDiff_rowSliceGlueLimitPotentialGen
#print axioms
  RicciFlow.Bamler.Structure.heatNormalizationGen_mul_exp_neg_rowSliceGlueLimitPotentialGen
#print axioms RicciFlow.Bamler.Structure.rowMetricCoord_sliceManifoldChartGen
#print axioms RicciFlow.Bamler.Structure.limitMetricCoord_sliceManifoldChartGen
