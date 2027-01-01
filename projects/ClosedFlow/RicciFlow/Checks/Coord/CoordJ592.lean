/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCentreCoordBoundProof

/-! # Axiom check J592: (CB-y) `WeakBckwdsDevFarCentreCoordBoundStatement`

`weakBckwdsDevFarCentreCoordBound` proves J581's frozen (CB-y) over the proved children
(CBy-1) `weakBckwdsDevSliceGradBound_of_baseMoment` (pole-at-centre (lip-G), no concentration
at `x'`) and (CBy-2) `weakBckwdsDevFarCentreGoodPoint`, with J580's (lip-I).
-/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms WeakBckwdsRowHyps.contMDiff_slice
#print axioms weakBckwdsDevSliceGradBound_of_baseMoment
#print axioms weakBckwdsDevFarCentreGoodPoint
#print axioms weakBckwdsDevFarCentreCoordBound_of_children
#print axioms weakBckwdsDevFarCentreCoordBound
#print axioms weakBckwdsDevFarCentreEarlyChart_of_lo_up_fp
