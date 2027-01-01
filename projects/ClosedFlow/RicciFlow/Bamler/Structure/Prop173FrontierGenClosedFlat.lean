/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierGenClosed
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGenClosed

/-! # Proposition 17.3 in dimension `n`, closed over nine premises

`prop173StatementGen_frontier_closed` with `hFlatG` discharged by Lane B's
`codimTwoFlatLimitScalarGen (hn : 2 ≤ n)`. The frontier uses `hFlatG` only when `2 ≤ n`; for
`n ≤ 1` the statement is disposed of by `lowDimensionRadiusTop` (no child is consumed), so no
dimension bound is added to the statement.

Open premises (owners as in `Prop173FrontierGenClosed.lean`): `hConeLimG` (C), `hLim` (A),
`hStaged` at `Δ = 3` (A), `hCSR` (C), `h1528` (C), `h1550` (A), `h1560` (A), `h1569` (A),
`hCone` (C).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition 17.3 in dimension `n` over its nine open premises.** -/
theorem prop173StatementGen_frontier_closed' {n : ℕ}
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hLim : CentredSplitStaticEntropyLimitStatementGen.{u} E n)
    (hStaged : NSplitConeLinkChartsStagedStatementGen'.{u} E n 3)
    (hCSR : CanonicalSplittingRegularity.{u} n 2)
    (h1528 : Thm1528NullSliceAEStatement.{u} E n 2)
    (h1550 : Thm1550Statement.{u} E n 2 (n - 2))
    (h1560 : Thm1560StaticStatement.{u} E n 2)
    (h1569 : Thm1569Statement.{u} E n 2)
    (hCone : SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2) :
    Prop173StatementGen.{u} E n := by
  by_cases hn : 2 ≤ n
  · exact prop173StatementGen_frontier_closed (codimTwoFlatLimitScalarGen hn) hConeLimG hLim
      hStaged hCSR h1528 h1550 h1560 h1569 hCone
  · exact prop173StatementGen_of_children lowDimensionRadiusTop
      (splitInteriorPoleNormalizationGen n) (fun _ h => absurd h hn) (fun _ h => absurd h hn)

end RicciFlow.Bamler.Structure
