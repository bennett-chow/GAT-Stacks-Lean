/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRadial
import RicciFlow.Bamler.Structure.RowSliceGenDefects
import RicciFlow.Bamler.Structure.RowSliceGenCharts
import RicciFlow.Bamler.Structure.RowSliceGenRadiusTail

/-! # Audit (Claude A): dimension-`n` row-slice siblings, bridges at `n = 4` and glue -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms rowSliceRadialTestSliceBoundStatementGen'_four
#print axioms rowSliceRadialTestAveragedLevelTwoStatementGen'_four
#print axioms rowSliceRadialTestMeasurableLevelTwoStatementGen'_four
#print axioms rowSliceDriftDefectAveragedLevelTwoStatementGen'_four
#print axioms rowSliceGradientDefectAveragedLevelTwoStatementGen'_four
#print axioms rowSliceSmallMassTimeRegularityLevelTwoStatementGen'_four
#print axioms rowSliceSmallRadialTailLevelTwoStatementGen'_four
#print axioms rowSliceClaimGoodSetLevelTwoStatementGen'_four
#print axioms rowSliceClaimRadialMassLevelTwoStatementGen'_four
#print axioms rowSliceRadialTestAveragedGen'_of_children
#print axioms rowSliceSmallRadialTailGen'_of_averaged
#print axioms rowSliceSmallRadialTailGen'_of_averagedChildren
#print axioms rowSliceDriftPointwiseLevelTwoStatementGen'_four
#print axioms rowSlicePairingMomentAveragedLevelTwoStatementGen'_four
#print axioms rowSliceGradientDefectAveragedGen'
#print axioms rowSliceDriftDefectAveragedGen'_of_children
#print axioms rowSliceChartCoreStatementGen'_four
#print axioms rowSliceCoreLocalChartsStatementGen'_four
#print axioms rowSlicePointKernelLimitStatementGen'_four
#print axioms rowSliceRadiusClaimTailLevelTwoStatementGen'_four
#print axioms rowSliceRadiusTailLevelTwoStatementGen'_four
#print axioms rowSliceRadiusTailGen'_of_children
#print axioms rowSliceRadiusClaimTailGen'_of_children
#print axioms rowSliceRadiusTailGen'_of_rowChildren
#print axioms rowSliceRadiusTailGen'_of_leaves
