import RicciFlow.Bamler.Structure.NoncollapsedRegularSubsetStar

/-! Axiom audit of `R ⊆ R*` below the final time for a general `T_∞` (Claude C). -/

open RicciFlow.Bamler.Structure

#check @noncollapsedRegularSubsetStar_of_children
#print axioms noncollapsedRegularSubsetStar_of_children
#check @noncollapsedRegularStar_of_children
#print axioms noncollapsedRegularStar_of_children
#check @NoncollapsedFLimit.exists_pointConvergesWithin
#print axioms NoncollapsedFLimit.exists_pointConvergesWithin
#check @NoncollapsedFLimit.rowRadius_pos
#print axioms NoncollapsedFLimit.rowRadius_pos
#print NoncollapsedRadiusTransferStatement
#print NoncollapsedChartRealizationStatement
