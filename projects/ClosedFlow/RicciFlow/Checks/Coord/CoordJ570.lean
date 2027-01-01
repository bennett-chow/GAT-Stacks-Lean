/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCoordKernelLocationLipProof

/-! # Axiom check J570: slab (KL), the concentration over (WC-x′), and the (lip) split

`weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab` proves (KL) on a regular kernel slab
(the frozen (KL) is false without it); the closers give the concentration child and hFarCoord
over (WC-x′) and (lip), and (lip) over the concentration, (lip-G) and (lip-I).
-/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab
#print axioms weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv'
#print axioms weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv'
#print axioms weakBckwdsDevNoExpansionFarCoordLocalLip_of_children
#print axioms weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_sliceGrad
