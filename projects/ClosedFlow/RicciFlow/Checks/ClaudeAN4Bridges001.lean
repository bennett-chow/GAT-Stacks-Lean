/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreToAlong
import RicciFlow.Bamler.Structure.RowSliceGlueChartN4Bridges

/-! # Axiom check for the core-to-glued-maps adapter and the `n = 4` regular-chart bridges -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.LimitRowGlueMapsCore.toSpacetimeMapsAlong'
#print axioms RicciFlow.Bamler.Structure.LimitRowGlueMapsCore.toSpacetimeMapsAlong'_map
#print axioms
  RicciFlow.Bamler.Structure.SplitStaticRows.pkbCorrespondence_eq_rowSlabCorrespondenceToLimitRow
#print axioms RicciFlow.Bamler.Structure.sliceInclusionGen_mem_limitRowStar
#print axioms RicciFlow.Bamler.Structure.rowSliceGlueLimitPotentialGen_four
#print axioms RicciFlow.Bamler.Structure.rowSliceGlueMetricRegularChart_of_gen
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialRegularChart_of_gen
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialTests_of_gen
#print axioms RicciFlow.Bamler.Structure.rowSliceGlueMetricRegularChart
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialRegularChart_of_sliceTransition
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialTests_of_sliceTransition
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialRegularChart_of_cpChildren
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialTests_of_cpChildren
#print axioms RicciFlow.Bamler.Structure.rowSliceRegularCore_of_coreTendsto_sliceTransition
#print axioms RicciFlow.Bamler.Structure.rowSliceRegularCore_of_coreTendsto_cpChildren
