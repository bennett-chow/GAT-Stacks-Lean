/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartRadiusProof
import RicciFlow.Bamler.Structure.RowSliceGenSliceDimStar

/-! # Axiom check: the dimension-`n` chart-radius and slice-dimension children (Lane A)

`#print axioms` for every theorem of `RowSliceGenChartRadiusProof.lean` and
`RowSliceGenSliceDimStar.lean`.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms mapCPConvergenceOn_const_smul_genA
#print axioms bilin_smul_smul_genA
#print axioms mapCInfConvergence_gram_of_unitReads_genA
#print axioms ClosedUnitRicciSource.rowMetricCoord_contDiffAt_genA
#print axioms RowSliceCoreGen.exists_eventually_normSq_rm04_le_genA
#print axioms RowSliceCoreGen.exists_curvatureRadius_floor_genA
#print axioms rowSliceCoreChartRadiusGen'_proved
#print axioms rowSliceCoreChartBallsGen'_proved
#print axioms SplitStaticRows.mem_range_sliceInclusionGen_of_regularStar
#print axioms rowSliceRegularSliceDimStatementGen'_of_regularStar
