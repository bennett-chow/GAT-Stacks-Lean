/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRankOneGramImprovementProof
import RicciFlow.Bamler.Structure.OriginalStoppingGramImprovementProof
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointOfPairChild

/-! PaperLean type and axiom check for the rank-one Gram improvement. -/

open RicciFlow.Bamler.Structure

#check @originalRankOneGramImprovement
#print axioms originalRankOneGramImprovement
#print axioms originalStoppingGramImprovement_of_rankOne_of_strongFirst
#print axioms originalStoppingPairEndpoint_of_pairChild
