/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular

/-! Axiom audit (Claude A): dense regular times below `0` without fixed-time nullity, and the
Theorem 15.60 consumers re-closed without the `Thm1560RegularSliceStatement` leaf
(`Thm1560RegularSliceNonCircular.lean`). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.thm1560RegularTimesDense
#print axioms RicciFlow.Bamler.Structure.thm1560NoEarlyDeath_of_dense
#print axioms RicciFlow.Bamler.Structure.thm1560NoEarlyDeath_of_translation
#print axioms RicciFlow.Bamler.Structure.thm1560LocalSurvival_of_leaves'
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularWorldlineComplete_of_leaves'
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularPointStaticChart_of_leaves'
#print axioms RicciFlow.Bamler.Structure.limitRowWindowStarSpaceTimeCoverGood
#print axioms RicciFlow.Bamler.Structure.thm1528RadiusSelection
#print axioms RicciFlow.Bamler.Structure.thm1560KernelTranslation
