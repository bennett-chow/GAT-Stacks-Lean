/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRankOneGramImprovementProof
import RicciFlow.Bamler.Structure.OriginalStoppingGramImprovementProof
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointAssembly

/-! # The stopping-pair endpoint from the single open pair child

With the rank-one improvement proved, the transformed strong pair at the original
positive stop depends only on `OriginalPairGramImprovementOfStrongFirstStatement`
(calibration, mixed smallness and last-diagonal interpolation at `k = 2`).
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The endpoint at the positive stop, conditional only on the pair analytic child. -/
theorem originalStoppingPairEndpoint_of_pairChild
    (h2 : OriginalPairGramImprovementOfStrongFirstStatement.{u, uE}) :
    OriginalStoppingPairEndpointStatement.{u, uE} :=
  originalStoppingPairEndpoint_of_gram_improvement
    (originalStoppingGramImprovement_of_rankOne_of_strongFirst
      originalRankOneGramImprovement h2)

end RicciFlow.Bamler.Structure
