import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleMass

/-! # Audit (Claude C): `NoncollapsedRFLimitPoleMassStatement` over the row child

Axiom closure of `noncollapsedRFLimitPoleMass_of_row`, which proves the frozen
`NoncollapsedRFLimitPoleMassStatement` (`BoxThm24b`) from the statement-only child
`NoncollapsedRFLimitRowMassStatement`, taken as a hypothesis; the closure should be the
standard three axioms. -/

#check @RicciFlow.Bamler.Structure.noncollapsedRFLimitPoleMass_of_row
#print axioms RicciFlow.Bamler.Structure.noncollapsedRFLimitPoleMass_of_row
#print axioms RicciFlow.Bamler.Structure.NoncollapsedRFLimit.eventually_mem_rowTimes
