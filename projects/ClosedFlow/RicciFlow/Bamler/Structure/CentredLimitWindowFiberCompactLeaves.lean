/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WindowSliceFlatProof
import RicciFlow.Bamler.Structure.WindowFiberLinkMapProof
import RicciFlow.Bamler.Structure.WindowFiberLinkLipschitzProof
import RicciFlow.Bamler.Structure.ShiftActionFiberChainProof
import RicciFlow.Bamler.Structure.FiberCompactOfLinkMapProof

/-! # (α3b′) over the move bound (β1a) alone

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7138. Of the six children of
`centredLimitWindowFiberCompact'_of_children`, (β0), (β1b), (β2a), (β2b) and (β3) are proved;
`centredLimitWindowFiberCompact'_of_moveBound` leaves only the generic move bound (β1a). -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(α3b′) over (β1a) alone.** -/
theorem centredLimitWindowFiberCompact'_of_moveBound
    (hMove : FlatIsometricActionMoveBoundStatement.{u}) :
    CentredLimitWindowFiberCompactStatement'.{u} E :=
  centredLimitWindowFiberCompact'_of_children windowSliceFlat hMove shiftActionFiberChain
    windowFiberLinkMap windowFiberLinkLipschitz fiberCompactOfLinkMap

end RicciFlow.Bamler.Structure
