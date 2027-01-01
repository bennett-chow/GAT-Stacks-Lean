/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitSingleAgeClosing
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGenClosed
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof
import RicciFlow.Bamler.Structure.Prop173FrontierGen
import RicciFlow.Bamler.Structure.Prop161General

/-! # Proposition 16.1 (`Prop_eps_reg_codim_2`) over the Claim alone

`EpsRegCodimTwoDomainStatement E` in every dimension, over the Claim `eq_tdrrm_q_bound`
(`CodimTwoTdrrmQBoundStatementGen`, RF-30-arxiv-2.tex lines 5803–5834) at `n = finrank E`:
`hFlatG` is `codimTwoFlatLimitScalarGen` (Theorem 9.31 along the rows), `hConeLimG` is the
single-age `codimTwoConeSliceLimitGen_of_claim`, and the half-space degree is
`codimTwoHalfSpaceDegreeGen`; for `finrank E ≤ 1` no input is used. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Prop 16.1 on closed unit sources, every dimension, over the Claim alone.** -/
theorem epsRegCodimTwoDomain_of_claim
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E (Module.finrank ℝ E)) :
    EpsRegCodimTwoDomainStatement.{u} E := by
  rcases le_or_gt (Module.finrank ℝ E) 1 with hn | hn
  · exact epsRegCodimTwoDomain_of_finrank_le_one hn
  · exact epsRegCodimTwoDomain_frontierGenN rfl (by omega) (codimTwoFlatLimitScalarGen hn)
      (codimTwoConeSliceLimitGen_of_claim hClaim) (codimTwoHalfSpaceDegreeGen _)

end RicciFlow.Bamler.Structure
