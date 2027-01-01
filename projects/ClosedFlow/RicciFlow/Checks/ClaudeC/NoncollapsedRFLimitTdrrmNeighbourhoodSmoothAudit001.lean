import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmNeighbourhoodSmooth

/-! Axiom audit of the smooth neighbourhood child of `Lem_tdrrm`
(`NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement`, Claude C). -/

open RicciFlow.Bamler.Structure

#print NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement
#check @noncollapsedRFLimitTdrrmNeighbourhoodSmooth
#print axioms noncollapsedRFLimitTdrrmNeighbourhoodSmooth
#check @exists_nhds_worldline_sliceBall
#print axioms exists_nhds_worldline_sliceBall
#check @NoncollapsedRFLimit.eventually_rows_thm924
#print axioms NoncollapsedRFLimit.eventually_rows_thm924
#check @noncollapsedRFLimitTdrrmNeighbourhood_of_child
#print axioms noncollapsedRFLimitTdrrmNeighbourhood_of_child
