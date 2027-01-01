/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordHeatDriftGenProof

/-! # Axiom check J193: the chart heat drift equation in dimension `n`

`centredChartCoordHeatDriftGen` proves `CentredChartCoordHeatDriftStatementGen E n`
(`CentredChartCoordHeatDriftGenProof.lean`); the chart family, the space-time slice child and
the split smoothness child in dimension `n` then rest on `CentredChartFamilyCoordSupStatementGen`
alone.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredChartCoordHeatDriftGen
#print axioms RicciFlow.Bamler.Structure.centredLimitSpaceTimeChartFamilyGen_of_coordSup
#print axioms RicciFlow.Bamler.Structure.centredLimitTieSpaceTimeSliceGen_of_coordSup
#print axioms RicciFlow.Bamler.Structure.centredLimitSplitSmoothGen_of_coordSup
