/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitBaseChangeRicciClosed

/-! # Check: `hbase` closed; Proposition 17.1 at `n = 4` over five leaves -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredBaseChangeFlowIsometry
#print axioms RicciFlow.Bamler.Structure.centredLimitBaseChangeRicci
#check @RicciFlow.Bamler.Structure.prop171Gen_four_of_fiveLeaves
#print axioms RicciFlow.Bamler.Structure.prop171Gen_four_of_fiveLeaves
