import RicciFlow.Bamler.Structure.SpacetimeSliceChartHopLiftSplit

/-! Axiom check for job J407: (d1-loc-hop) `SpacetimeSliceChartHopLiftStatement` over
(H-i) `SpacetimeSliceBackwardLocalLipschitzStatement`, (H-ii) `SpacetimeSliceLiftClosureStatement`
and (H-iii) `RiemannianLocalLipschitzContinuationStatement`; (H-ii) proved. -/

open RicciFlow.Bamler.Structure

#print axioms spacetimeSliceLiftClosure
#print axioms spacetimeSliceChartHopLift_of_children
#print axioms spacetimeSliceChartHopLift_of_localLipschitz_continuation
#print axioms nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopGrandchildren
