/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitReachBoundProof

/-! Axiom audit (Claude A): the reach bound 7a-1a(i)(b) over the limit-to-row `W₁` transfer
child (`CentredLimitSplitReachBoundProof.lean`), and the proved helpers it uses. Bamler III,
arXiv:2009.03243v2. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredLimitSplitReachBound_of_transfer
#print axioms RicciFlow.Bamler.Structure.centredLimitPointsConverge_time_eq_rb
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.poleSource_conjugateKernelMeasure_eq_rb
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.slab_wasserstein_eq_rb
