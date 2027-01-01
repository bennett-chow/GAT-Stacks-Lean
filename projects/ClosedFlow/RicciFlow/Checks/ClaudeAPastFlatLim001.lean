/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitChartsProof

/-! # Axiom check: the past flat limit charts over developing charts and `Γ = 1`

`centredPastFlatLimitCharts_of_children` closes `CentredPastFlatLimitChartsStatement` over
`CentredPastFlatDevelopingChartsStatement` and `CentredPastFlatChartsInjectiveStatement`.
The other theorems are unconditional.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.splittingStart_le_pastWindow
#print axioms RicciFlow.Bamler.Structure.pastWindow_subset_regular
#print axioms RicciFlow.Bamler.Structure.CentredDevelopingCharts.exists_centredChartsRegular
#print axioms RicciFlow.Bamler.Structure.centredPastFlatLimitCharts_of_children
