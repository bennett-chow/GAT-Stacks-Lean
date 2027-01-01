/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569RowWEntropyProof

/-! # Axiom check J584: Theorem 15.69 (Sc-1a), row Nash convergence gives `𝒲 → W`

`thm1569RowWEntropyOfNash` proves `Thm1569RowWEntropyOfNashStatement E` outright, via the
real-analysis secant bracket and the row bracket from the proved entropy derivative and
`𝒲` monotonicity.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.secant_bracket_of_antitone_deriv
#print axioms RicciFlow.Bamler.Structure.limitRow_secant_bracket
#print axioms RicciFlow.Bamler.Structure.thm1569RowWEntropyOfNash
