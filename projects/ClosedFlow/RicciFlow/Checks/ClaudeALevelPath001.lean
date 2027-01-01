/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularLevelSmoothPathProof

/-! Axiom audit (Claude A): `RegularLevelSmoothPathStatement`
(`RegularLevelSmoothPathProof.lean`). -/

set_option autoImplicit false

#check (RicciFlow.Bamler.Structure.regularLevelSmoothPath :
  RicciFlow.Bamler.Structure.RegularLevelSmoothPathStatement)
#print axioms RicciFlow.Bamler.Structure.regularLevelSmoothPath
#print axioms RicciFlow.Bamler.Structure.levelPath_local_euclidean
#print axioms RicciFlow.Bamler.Structure.levelPath_local_manifold
#print axioms RicciFlow.Bamler.Structure.LevelFlatPath.symm
#print axioms RicciFlow.Bamler.Structure.LevelFlatPath.trans
#print axioms RicciFlow.Bamler.Structure.levelPath_step_eventually_zero
#print axioms RicciFlow.Bamler.Structure.levelPath_step_eventually_one
