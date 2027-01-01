import RicciFlow.Bamler.Structure.BoxThm24b
import RicciFlow.Bamler.Structure.Box210NullEvery

/-! # Audit (Claude C): ConeALE box #8 and `Box210NullEveryStatement`

Axiom closures of `bamStruct_thm_2_4b_of_children` and `box210NullEvery_of_children`. Both are
closed over the statement-only children `NoncollapsedRFLimitPoleMassStatement`,
`NoncollapsedRFLimitSingularCoverStatement` and `NoncollapsedRFLimitStarCoverStatement`, which
enter as hypotheses, so the closures should be the standard three axioms. -/

#print axioms RicciFlow.Bamler.Structure.bamStruct_thm_2_4b_of_children
#print axioms RicciFlow.Bamler.Structure.box210NullEvery_of_children
#print axioms RicciFlow.Bamler.Structure.isMeasureZeroSubset_of_setCovers
