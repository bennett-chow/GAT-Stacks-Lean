/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitDisjointPackingProof

/-! # Axiom check for the row covering, its passage to the limit and the limit basic covering

`rowBasicCovering` (Bamler I, Theorem 9.11 on the rows), `noncollapsedRFLimitPassCovering`
(Bamler III, `Lem_pass_covering_limit`), `noncollapsedRFLimitDisjointPacking` and
`noncollapsedRFLimitBasicCovering` have no child. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms wassersteinOnePrimal_kernelProbability_eq_on
#print axioms mem_parabolicNeighborhood_iff_mem_transportNeighborhoodOn
#print axioms rowBasicCovering
#print axioms NoncollapsedRFLimit.exists_pairRow_cover
#print axioms noncollapsedRFLimitPassCovering
#print axioms noncollapsedRFLimitDisjointPacking
#print axioms noncollapsedRFLimitBasicCovering
