/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WindowSliceFlatProof
import RicciFlow.Bamler.Structure.WindowFiberLinkMapProof

/-! Statement check and axiom audit (Claude A): children (β0) `WindowSliceFlatStatement` and
(β2a) `WindowFiberLinkMapStatement` of (α3b′) (Bamler III, arXiv:2009.03243v2, TeX 7138–7143;
`CentredLimitWindowFiberCompactChildren.lean`). -/

set_option autoImplicit false

#check (RicciFlow.Bamler.Structure.windowSliceFlat :
  RicciFlow.Bamler.Structure.WindowSliceFlatStatement)
#check (RicciFlow.Bamler.Structure.windowFiberLinkMap :
  RicciFlow.Bamler.Structure.WindowFiberLinkMapStatement)

#print axioms RicciFlow.Bamler.Structure.windowSliceFlat
#print axioms RicciFlow.Bamler.Structure.windowFiberLinkMap
