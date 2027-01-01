/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop161OverClaim
import RicciFlow.Bamler.Structure.CodimTwoTdrrmQBoundLocalProof

/-! # Proposition 16.1 (`Prop_eps_reg_codim_2`), proved

`EpsRegCodimTwoDomainStatement E` in every dimension with no hypotheses: the Claim
`eq_tdrrm_q_bound` is `codimTwoTdrrmQBound_of_local` (local radius floor; deviation recorded in
`CodimTwoTdrrmQBoundLocal.lean` and source-corrections/
the project notes §1), and `hConeLimG` is the single-age
route `codimTwoConeSliceLimitGen_of_claim`. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hConeLimG`, proved** (general `n`). -/
theorem codimTwoConeSliceLimitGen {n : ℕ} : CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_claim codimTwoTdrrmQBound_of_local

/-- **Prop 16.1 on closed unit sources, every dimension, proved.** -/
theorem epsRegCodimTwoDomain : EpsRegCodimTwoDomainStatement.{u} E :=
  epsRegCodimTwoDomain_of_claim codimTwoTdrrmQBound_of_local

end RicciFlow.Bamler.Structure
