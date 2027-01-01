/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitToRowKernelWasserstein
import RicciFlow.Bamler.Structure.CentredRowPolePointKernelBoundProof

/-! Axiom audit (Claude A): `CentredRowPolePointKernelBoundStatement` (α2a,
`CentredRowPolePointKernelBoundProof.lean`), its children `CentredRowPoleConvergesStatement`
(α2c) and `LimitToRowKernelWassersteinStatement` (`LimitToRowKernelWasserstein.lean`), and the
row transfer. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.limitToRowKernelWasserstein_le
#print axioms RicciFlow.Bamler.Structure.centredRowPoleConverges
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.centredRowSlab_wassersteinOnePrimal_eq
#print axioms RicciFlow.Bamler.Structure.centredRowPolePointKernelBound_of_children
#print axioms RicciFlow.Bamler.Structure.centredRowPolePointKernelBound
