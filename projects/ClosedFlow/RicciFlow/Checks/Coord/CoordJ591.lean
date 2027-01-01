/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCentreKernelDistProof

/-! # Axiom check J591: (CB-lo), (CB-up) and (E12) over (CB-y) and (FP)

(CB-lo) the centre of a far point is far from the base kernel, (CB-up) the centre of a nearby
point stays near the base kernel (regular window), and the reduced (E12) closer.
-/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms weakBckwdsDevCentreKernelDistLower
#print axioms weakBckwdsDevCentreKernelDistUpper
#print axioms weakBckwdsDevFarCentreEarlyChart_of_coordBound
