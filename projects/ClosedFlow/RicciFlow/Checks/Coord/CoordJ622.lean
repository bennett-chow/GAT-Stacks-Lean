/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisPoleShiftedGradEnergyProof

/-! # Axiom check J622: (Q-1b) and the closer (OAy-2a)

`weakBckwdsDevOffAxisPoleShiftedGradEnergy` proves (Q-1b)
`WeakBckwdsDevOffAxisPoleShiftedGradEnergyStatement`; `weakBckwdsDevOffAxisPoleSecondMoment`
proves (OAy-2a) `WeakBckwdsDevOffAxisPoleSecondMomentStatement` over the proved (Q-1a).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.integral_abs_le_pole_l2_slice
#print axioms RicciFlow.Bamler.Structure.WeakBckwdsRowHyps.eventually_scalar_ge_neg_age
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevOffAxisPoleShiftedGradEnergy
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevOffAxisPoleSecondMoment
