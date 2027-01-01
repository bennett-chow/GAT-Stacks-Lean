/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarSliceGradBoundProof

/-! # Axiom check J579: (lip-G) the slice gradient bound near a concentrated pole

(G-1) the `W₁` distance to the earlier pole, (G-2) the pole transfer to an earlier pole,
(G-3) the one-row subsolution bound, (lip-G) itself, and hFarCoord over (WC-x′) and (lip-I).
-/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms poleL2TransferConstantShift_pos
#print axioms integral_abs_le_pole_l2_shift
#print axioms integral_weakBckwdsDevDist_le_of_concentration
#print axioms gradSq_le_integral_of_heat
#print axioms weakBckwdsDevFarSliceGradBound
#print axioms weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI
