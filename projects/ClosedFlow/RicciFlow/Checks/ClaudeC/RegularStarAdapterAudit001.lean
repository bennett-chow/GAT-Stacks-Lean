import RicciFlow.Bamler.Structure.NoncollapsedRegularStarAdapter

/-! Axiom audit of the `R* = R` adapter of D01 (Claude C). -/

open RicciFlow.Bamler.Structure

#check @NoncollapsedFLimit.regularStar_subset_regularPart
#print axioms NoncollapsedFLimit.regularStar_subset_regularPart
#check @noncollapsedRegularStar_of_subset
#print axioms noncollapsedRegularStar_of_subset
#print axioms noncollapsedRegularSubsetStar_of_regularStar
