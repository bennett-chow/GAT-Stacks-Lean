/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WorkingAssumptionThree
import RicciFlow.Bamler.Structure.EpsRegCodimTwo

/-! PaperLean type and axiom check for the Δ = 2, 3 working-assumption reductions. -/

open RicciFlow.Bamler.Structure

#check @workingAssumptionThree_of_allScales_of_codimTwo
#check @workingAssumptionThree_of_prop173
#check @workingAssumptionTwo_of_children
#check @canonicalCodimTwoRegularity_of_children
#check @canonicalSplittingRegularity_two_of_children
#print axioms workingAssumptionThree_of_prop173
#print axioms workingAssumptionTwo_of_children
#print axioms canonicalCodimTwoRegularity_of_children
#print axioms canonicalSplittingRegularity_two_of_children
