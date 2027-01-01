/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointProof

/-! PaperLean type and axiom check for the unconditional stopping-pair endpoint. -/

open RicciFlow.Bamler.Structure

#check @originalPairGramImprovementOfStrongFirst
#check @originalStoppingGramImprovement
#check @originalStoppingPairEndpoint
#print axioms originalPairGramImprovementOfStrongFirst
#print axioms originalStoppingGramImprovement
#print axioms originalStoppingPairEndpoint
#print OriginalStoppingPairEndpointStatement
