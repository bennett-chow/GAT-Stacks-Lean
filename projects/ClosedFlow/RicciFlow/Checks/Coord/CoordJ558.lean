/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof

/-! # Axiom check J558: (Q-E) and its closers

`weakBckwdsDevFarPoleGradEnergyAge` proves (Q-E) `WeakBckwdsDevFarPoleGradEnergyAgeStatement`;
the closers give (SM-2), the no-expansion far-coordinate second moment, (FC-M-Q) and FC.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.integral_abs_le_pole_l2_age
#print axioms RicciFlow.Bamler.Structure.WeakBckwdsRowHyps.eventually_scalar_ge_neg_one_age
#print axioms RicciFlow.Bamler.Structure.WeakBckwdsRowHyps.eventually_nash_age
#print axioms RicciFlow.Bamler.Structure.WeakBckwdsRowHyps.eventually_gram_l2_age
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevFarPoleGradEnergyAge
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevFarCoordPoleGradEnergy
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevNoExpansionFarCoordSecondMoment
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevStaticConeFarPoleSecondMoment
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevStaticConeFarCoord
