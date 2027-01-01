/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalPairGramImprovementProof
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointOfPairChild

/-! # The transformed strong pair at the original positive stop

Bamler III, arXiv:2009.03243v2, `Prop_Transformation_Theorem` with
`Lem_transformation_estimates`, applied at the positive stopping radius of the
proof of `Prop_good_fibers` (Proposition 17.3), on the actual original closed rows.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The strict Gram improvement at passing radii on the original rows. -/
theorem originalStoppingGramImprovement : OriginalStoppingGramImprovementStatement.{u, uE} :=
  originalStoppingGramImprovement_of_rankOne_of_strongFirst
    originalRankOneGramImprovement originalPairGramImprovementOfStrongFirst

/-- **The transformed strong pair at the original positive stop.** -/
theorem originalStoppingPairEndpoint : OriginalStoppingPairEndpointStatement.{u, uE} :=
  originalStoppingPairEndpoint_of_pairChild originalPairGramImprovementOfStrongFirst

end RicciFlow.Bamler.Structure
