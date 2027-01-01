import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowMass

/-! Axiom audit of the row form of `Lem_nu_Pstar_bound` over the Nash child (Claude C). -/

open RicciFlow.Bamler.Structure

#print NoncollapsedRFLimitRowMassStatement
#print NoncollapsedRFLimitRowNashStatement
#check @noncollapsedRFLimitRowMass_of_nash
#print axioms noncollapsedRFLimitRowMass_of_nash
#check @noncollapsedRFLimitPoleMass_of_nash
#print axioms noncollapsedRFLimitPoleMass_of_nash
#print axioms SmoothSeq.rowSolution
