import RicciFlow.Bamler.Structure.NoncollapsedChartRealization

/-! Axiom audit of the chart realization of Definition 9.20 from a radius floor (Claude C). -/

open RicciFlow.Bamler.Structure

#print NoncollapsedChartRealizationStatement
#check @noncollapsedChartRealization
#print axioms noncollapsedChartRealization
#check @ClosedPointedRicciSequence.exists_rowRegularChart
#print axioms ClosedPointedRicciSequence.exists_rowRegularChart
#check @NoncollapsedFLimit.eventually_mem_rowFlow_parabolicNeighborhood
#print axioms NoncollapsedFLimit.eventually_mem_rowFlow_parabolicNeighborhood
#check @noncollapsedRegularSubsetStar_of_radiusTransfer
#print axioms noncollapsedRegularSubsetStar_of_radiusTransfer
#check @noncollapsedRegularStar_of_radiusTransfer
#print axioms noncollapsedRegularStar_of_radiusTransfer
