/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLineConstancyNoLem1527
import RicciFlow.Bamler.Structure.Thm1560RowCentreVaryingProof

/-! # Theorem 15.50 (v) over its five line children

Bamler III, arXiv:2009.03243v2, Theorem 15.50 (v). The limit cutoff child of
`thm1550EntropyLineConstancy_of_children'` is the proved `thm1560LimitCutoff'_closed`, so
`thm1550EntropyLineConstancy_of_lineChildren` states the constancy of the integrated entropy
along `y∞_l`-lines over the five line children of `Thm1550EntropyLineConstancyChildren.lean`
only; it is conditional on these five. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.50 (v) over its five line children** (the limit cutoff filled). -/
theorem thm1550EntropyLineConstancy_of_lineChildren {n Δ k : ℕ}
    (hInt : Thm1550LineTruncIntegrableStatement.{u} E k)
    (hDel : Thm1550LineTruncDeltaLimitStatement.{u} E k)
    (hRlim : Thm1550LineTruncCutoffLimitStatement.{u} E k)
    (hDer : Thm1550LineKernelDerivStatement.{u} E k)
    (hSlope : Thm1550LineTruncSlopeStatement.{u} E k) :
    Thm1550EntropyLineConstancyStatement.{u} E n Δ k :=
  thm1550EntropyLineConstancy_of_children' thm1560LimitCutoff'_closed hInt hDel hRlim hDer hSlope

end RicciFlow.Bamler.Structure
