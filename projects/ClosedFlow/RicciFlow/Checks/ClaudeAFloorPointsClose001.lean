/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowFloorPointsCloseProof

/-! Axiom audit (Claude A): floor points with a common limit are close along limit rows
(`LimitRowFloorPointsCloseStatement'`), with the generic kernel-closeness step (C3). -/

set_option autoImplicit false

#print axioms Bamler.SmoothFlow.metricFlowOfRicciFlowOn_edist_lt_of_ricci_le
#print axioms RicciFlow.Bamler.Structure.limitRow_slab_edist_lt_of_floor
#print axioms RicciFlow.Bamler.Structure.limitRow_eventually_shiftStart_le
#print axioms RicciFlow.Bamler.Structure.limitRowFloorPointsClose'
