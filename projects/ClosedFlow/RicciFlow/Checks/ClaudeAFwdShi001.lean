/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ForwardWindowShiProof

/-! # Axiom check: Shi's estimates on the fixed forward window

`forwardWindowCurvDerivBound` (the Shi step, proved) and `forwardWindowShi_of_hamilton`
(`ForwardWindowShiStatement` over the named child `ForwardWindowHamiltonStatement`,
Hamilton's coordinate lemma on the closed window `[-1/16, 1/8]`).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.forwardWindowCurvDerivBound
#print axioms RicciFlow.Bamler.Structure.forwardWindowShi_of_hamilton
