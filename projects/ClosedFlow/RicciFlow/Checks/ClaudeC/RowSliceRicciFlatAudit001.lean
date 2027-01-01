import RicciFlow.Bamler.Structure.ConeLimitRowSliceRicciFlat

/-! # Axiom audit for Ricci flatness of row-slice presentations

Prints the axiom closures of `rowSliceRicciFlat` (the frozen
`RowSliceRicciFlatStatement`) and of its supporting lemmas.
-/

#check @RicciFlow.Bamler.Structure.rowSliceRicciFlat
#print axioms RicciFlow.Bamler.Structure.rowSliceRicciFlat
#print axioms RicciFlow.Bamler.Structure.ChartScalar.ricciTensor_mfderiv_eq_jetRicci
#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.hasDerivAt_inner
#print axioms RicciFlow.Bamler.Structure.metricRicciAt_eq_zero_of_basis
#print axioms RicciFlow.Bamler.Structure.RowSlicePresentation.eventually_injective_mfderiv_chart
