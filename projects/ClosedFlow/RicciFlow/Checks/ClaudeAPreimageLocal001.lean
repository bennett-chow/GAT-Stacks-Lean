/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageLocalLimitDiag

/-! # Axiom check for the local preimage limit by a diagonal argument

`codimTwoSliceWindowPreimageLocalLimit_of_pointSubseq` proves
`CodimTwoSliceWindowPreimageLocalLimitStatementGen` over the named child
`CodimTwoSlicePreimagePointSubseqStatementGen`; the diagonal argument and the locality
lemmas are proved.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Manifold.mapCInfConvergenceOnCompacts_comp_tendsto
#print axioms RicciFlow.Analysis.Manifold.mapCInfConvergenceOnCompacts_mono
#print axioms RicciFlow.Analysis.Manifold.localReadConvergence_iff
#print axioms RicciFlow.Analysis.Manifold.LocalReadConvergenceAt.congr
#print axioms RicciFlow.Analysis.Manifold.LocalReadConvergenceAt.reindex
#print axioms RicciFlow.Analysis.Manifold.exists_subseq_of_local_subseq
#print axioms RicciFlow.Bamler.Structure.IsRegularSliceIsometricPatch.congr
#print axioms RicciFlow.Bamler.Structure.MetricFlow.eq_of_tendsto_regularPart
#print axioms RicciFlow.Bamler.Structure.codimTwoSliceWindowPreimageLocalLimit_of_pointSubseq
