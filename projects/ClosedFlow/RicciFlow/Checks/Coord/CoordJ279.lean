/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitGenPort

/-! # Axiom check J279: (W-Gen) over its three ported children

`centredPastWindowTiedLimitGen'_of_children` closes `CentredPastWindowTiedLimitStatementGen E n`
over (B′-Gen), (L-Gen) and (H-Gen) (`CentredPastWindowTiedLimitGenPort.lean`); (G′) and the
Gen past splitting ingredients are proved.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredPastWindowPointwiseGen_of_coordBound
#print axioms RicciFlow.Bamler.Structure.centredPastWindowTiedLimitGen'_of_children
