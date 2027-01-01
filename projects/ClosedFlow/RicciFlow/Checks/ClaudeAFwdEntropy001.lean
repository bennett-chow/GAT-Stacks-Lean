/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPoleForwardEntropyProof

/-! Proof audit (Claude A): `centredPoleForwardEntropy` proves
`CentredPoleForwardEntropyStatement` (`CentredPastFlatLimitAdapterChildren.lean`). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @CentredPoleForwardEntropyStatement
#check @centredPoleForwardEntropy
#print axioms centredPoleForwardEntropy
