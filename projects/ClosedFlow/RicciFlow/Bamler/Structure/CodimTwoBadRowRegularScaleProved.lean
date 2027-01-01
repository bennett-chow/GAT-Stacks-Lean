/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved
import RicciFlow.Bamler.Structure.LimitRowRegularScaleFromVarying
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleFromGeneral
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceTailAssembly

/-! # The bad-row regular-scale children, proved; the `Δ = 1` slice leaves over what remains

`limitRowRegularScaleSubconverge'` and `limitRowRegularScaleLimitCompact'` (proved through
`PointLimit′`) give the unprimed limit-row statements (`…_of_varying`) and so the frozen bad-row
children. Consequently `CodimTwoRegularSliceAtAgeStatement` rests on the tail slice convergence
alone, and `CodimTwoRegularSliceConeDataAtAgeStatementGen` on the tail, compact capture,
singular-slice-not-full and the three row children.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The bad-row subconvergence child, proved.** -/
theorem codimTwoBadRowRegularScaleSubconverge {n : ℕ} :
    CodimTwoBadRowRegularScaleSubconvergeStatement.{u} E n :=
  codimTwoBadRowRegularScaleSubconverge_of_general
    (limitRowRegularScaleSubconverge_of_varying limitRowRegularScaleSubconverge')

/-- **The bad-row compact-capture child, proved.** -/
theorem codimTwoBadRowRegularScaleLimitCompact {n : ℕ} :
    CodimTwoBadRowRegularScaleLimitCompactStatement.{u} E n :=
  codimTwoBadRowRegularScaleLimitCompact_of_general
    (limitRowRegularScaleLimitCompact_of_varying limitRowRegularScaleLimitCompact')

/-- **`CodimTwoRegularSliceAtAgeStatement` over the tail slice convergence alone.** -/
theorem codimTwoRegularSliceAtAge_of_tailOnly {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n) :
    CodimTwoRegularSliceAtAgeStatement.{u} E n :=
  codimTwoRegularSliceAtAge_of_tailOpen hconv codimTwoBadRowRegularScaleSubconverge
    codimTwoBadRowRegularScaleLimitCompact

/-- **`CodimTwoRegularSliceConeDataAtAgeStatementGen` over the remaining open children.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_remaining {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hcap : RegularPartCompactCaptureStatement.{u} E n)
    (hfull : CodimTwoBadRowSingularSliceNotFullStatement.{u} E n)
    (hent : CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowStaticStatementGen.{u} E n)
    (hsplit : CodimTwoTdrrmRowSplitStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tailOpen hconv codimTwoBadRowRegularScaleSubconverge
    codimTwoBadRowRegularScaleLimitCompact hcap hfull hent hstatic hsplit

end RicciFlow.Bamler.Structure
