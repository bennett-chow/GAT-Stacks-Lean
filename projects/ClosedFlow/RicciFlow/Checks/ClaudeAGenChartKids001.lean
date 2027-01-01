/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRegularCoreKids
import RicciFlow.Bamler.Structure.RowSliceGenChartBallsKids
import RicciFlow.Bamler.Structure.RowSliceGenGoodPointsKids

/-! # Axiom check: the dimension-`n` chart-core children (Lane A)

`#print axioms` for every theorem of `RowSliceGenRegularCoreKids.lean`,
`RowSliceGenChartBallsKids.lean` and `RowSliceGenGoodPointsKids.lean`.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms isEmbedding_sliceInclusionGen
#print axioms sliceManifold_sigmaCompactSpace_gen
#print axioms rowSliceRegularCoreStatementGen'_of_children
#print axioms exists_pullback_coeff_lower_gen
#print axioms le_bilin_of_unit_gen
#print axioms RowSliceCoreGen.eventually_ball_subset_image
#print axioms rowSliceCoreChartBallsStatementGen'_of_radius
#print axioms rowSliceGoodPointsCloseStatementGen'_of_children
