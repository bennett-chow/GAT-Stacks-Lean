/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberFloorLimitGenProof

/-! # Axiom check J245: child 7a-4 in dimension `n`, the fiber floor in the limit

`centredLimitFiberFloorLimitGen` proves `CentredLimitFiberFloorLimitStatementGen E n`
(`CentredLimitFiberFloorLimitGenProof.lean`), the port of the `n = 4` lift tree.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.riemannianPathELength_le_unitCurveLength
#print axioms RicciFlow.Bamler.Structure.intrinsicFiberFloorAtGen_curve
#print axioms RicciFlow.Bamler.Structure.centredLimitFiberFloorLimitGen_of_lift
#print axioms RicciFlow.Bamler.Structure.centredLimitFiberLiftGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredLimitCentreCaptureGen
#print axioms RicciFlow.Bamler.Structure.fiberLiftCoreGen_eq_of_coords
#print axioms RicciFlow.Bamler.Structure.centredLimitFiberLiftCoreGen
#print axioms RicciFlow.Bamler.Structure.centredLimitFiberFloorLimitGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredLimitFiberFloorLimitGen
