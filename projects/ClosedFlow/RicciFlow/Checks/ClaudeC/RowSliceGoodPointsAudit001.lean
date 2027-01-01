import RicciFlow.Bamler.Structure.ConeLimitRowSliceGoodPoints

/-! Axiom audit of the compactness of good row points
(`RowSliceGoodPointsSubconvergeStatement`, Claude C), over the named child
`RowSlicePointKernelLimitStatement`. -/

open RicciFlow.Bamler.Structure

#print RowSlicePointKernelLimitStatement
#check @rowSliceGoodPointsSubconverge_of_pointKernelLimit
#print axioms rowSliceGoodPointsSubconverge_of_pointKernelLimit
#print axioms conjugateFlowConvergesWithinOnCompacts_reindex_congr
#print axioms ClosedUnitRicciSource.kernelSlabConjugate_support_eq_univ
#print axioms ClosedUnitRicciSource.half_le_kernelSlabPair_ball
