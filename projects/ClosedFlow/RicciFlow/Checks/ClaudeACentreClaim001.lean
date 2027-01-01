/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreClaimProof

/-! Statement-freeze audit (Claude A): the two children of `CentredLimitCentreClaimStatement`
(`CentredLimitCentreClaimProof.lean`) and the proved assembly. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @CentredLimitCentreClaimStatement
#check @CentredLimitCentreSubconvergeStatement
#check @CentredLimitCentreChartStatement
#print axioms centredLimitCentreClaim_of_children
