/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageLimitProof
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageLocalLimitDiag
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageSeqContinuityProof

/-!
# The slice preimage limit, closed

`CodimTwoSliceWindowPreimageLimitStatementGen` with no hypotheses, by the chain
sequential continuity → capture near one point → Arzelà–Ascoli near one point → local limit
(diagonal argument) → preimage limit.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slice preimage limit** (`CodimTwoSliceWindowPreimageLimitStatementGen`), closed. -/
theorem codimTwoSliceWindowPreimageLimitGen {n : ℕ} :
    CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n :=
  codimTwoSliceWindowPreimageLimit_of_localLimit
    (codimTwoSliceWindowPreimageLocalLimit_of_pointSubseq
      (codimTwoSlicePreimagePointSubseq_of_capture
        (codimTwoSlicePreimagePointCapture_of_seqContinuity
          codimTwoSlicePreimageSeqContinuity)))

end RicciFlow.Bamler.Structure
