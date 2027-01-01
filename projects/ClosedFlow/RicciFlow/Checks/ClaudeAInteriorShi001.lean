/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalInteriorShi
import RicciFlow.Bamler.Structure.CentredForwardInteriorShiProof

/-! # Check: local interior Shi estimate and the centred forward interior Shi parent

Audits `localInteriorShi` (proved from the DifferentialGeometry local Shi estimate) and
`centredForwardInteriorShi_of_children` (over children A and B, which are hypotheses).
-/

set_option autoImplicit false

#print axioms RicciFlow.Geometry.Flow.LocalInteriorShi.localInteriorShi
#print axioms RicciFlow.Bamler.Structure.centredForwardInteriorShi_of_children
