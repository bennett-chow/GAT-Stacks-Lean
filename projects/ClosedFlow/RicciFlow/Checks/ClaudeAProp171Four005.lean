/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV8

/-! # Check: hchart and hD proved; Proposition 17.1 at `n = 4` over six leaves -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.prop171Gen_four_of_sixLeaves
#print axioms RicciFlow.Bamler.Structure.centredLimitCentreChart
#print axioms RicciFlow.Bamler.Structure.centredBaseKernelFloor
#print axioms RicciFlow.Bamler.Structure.prop171Gen_four_of_sixLeaves
