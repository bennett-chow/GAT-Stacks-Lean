/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChartTimeVariation

/-! Axiom audit of the regular-chart slice metric child over its fixed-base-time form
(`RowSliceGenGlueMetricChartProof.lean`). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms MapCPConvergenceOn.timeShift
#print axioms rowSliceGlueMetricRegularChartGen_of_fixedTime
#print axioms norm_iteratedFDeriv_comp_snd_le
#print axioms MapCPConvergenceOn.of_timeVariation
#print axioms LimitRowSpacetimeMapsAlong'.eventually_contDiffAt_rowMetricCoord
#print axioms rowSliceGlueMetricFixedTimeGen_of_timeVariation
