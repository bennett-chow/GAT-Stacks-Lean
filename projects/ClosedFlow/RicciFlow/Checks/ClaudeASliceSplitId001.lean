/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceSplitIdentitiesProof

/-! # Axiom check for the chart identities on the slice manifold

Bamler III, arXiv:2009.03243v2, child 7a-3(i-a), `SliceSplitIdentitiesStatement`. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.sliceSplitIdentities
#print axioms RicciFlow.Bamler.Structure.SliceSplitIdentities.inner_gradientFun_localPull
#print axioms RicciFlow.Bamler.Structure.SliceSplitIdentities.hessFun_eq_zero_of_localPull
#print axioms RicciFlow.Bamler.Structure.SliceSplitIdentities.hessTensorAt_eq_zero_iff
