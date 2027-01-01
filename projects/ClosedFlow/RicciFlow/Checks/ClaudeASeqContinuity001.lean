/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageSeqContinuityProof

/-! Check: sequential continuity of the slice preimages
(`CodimTwoSlicePreimageSeqContinuityStatementGen`), and the capture near one point over it. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.riemannianEDistOf_le_of_pullback_segment
#print axioms RicciFlow.Bamler.Structure.exists_eventually_bilin_le_of_mapCP
#print axioms RicciFlow.Bamler.Structure.codimTwoSlicePreimageSeqContinuity
#print axioms RicciFlow.Bamler.Structure.codimTwoSlicePreimagePointCapture_of_seqContinuity
