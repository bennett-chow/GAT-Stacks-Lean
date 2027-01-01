/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlatSegmentGenProof

/-! # Axiom check J413: (P-a-Gen), (ST-a-Gen) and (SL-1-Gen) over the chart-level child (P-a-1)

`centredWindowLevelFlatSegmentGen_of_chartSegment` proves (P-a)
`CentredWindowLevelFlatSegmentStatementGen E n` over `WindowChartLevelFlatSegmentStatement`;
(ST-a) and (SL-1) follow over the same child (the time link and (ST-b) are proved).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredWindowLevelFlatSegmentGen_of_chartSegment
#print axioms RicciFlow.Bamler.Structure.centredWindowLevelSegmentPathGen_of_chartSegment
#print axioms RicciFlow.Bamler.Structure.centredWindowLevelSegmentStepGen_of_chartSegment
