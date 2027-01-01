/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173NormalizationGen
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenClosed
import RicciFlow.Bamler.Structure.Prop173CompletenessGenClosed
import RicciFlow.Bamler.Structure.Prop173EntropyGapGen
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof

/-! # Proposition 17.3 in dimension `n`: the frontier over its open premises

Bamler III, arXiv:2009.03243v2, `Prop_eps_reg_codim_4_weaker` (TeX line 6003).

`prop173StatementGen_frontier_closed` applies `prop173StatementGen_frontier` to its six proved
leaves (`lowDimensionRadiusTop`, `splitInteriorPoleNormalizationGen`,
`selectedFiberFloorReductionGen`, `nSplitConeLinkCompletenessGen`, `negativeEntropyGapGen`,
`codimTwoHalfSpaceDegreeGen`). The open premises, with statement, file and owner lane:

* `CodimTwoFlatLimitScalarStatementGen` (`hFlatG`, CodimTwoAlmostStaticGeneric.lean:43):
  B's Along path;
* `CodimTwoConeSliceLimitStatementGen` (`hConeLimG`, CodimTwoStaticConeGeneric.lean:153): C;
* `CentredSplitStaticEntropyLimitStatementGen` (`hLim`, Prop173FrontierGen.lean:815): A;
* `NSplitConeLinkChartsStagedStatementGen'` at `Δ = 3` (`hStaged`,
  Prop173FrontierGen.lean:449): A;
* `CanonicalSplittingRegularity n 2` (`hCSR`, CanonicalSplittingRegularity.lean:29): C;
* `Thm1528NullSliceAEStatement E n 2` (`h1528`, Thm1528DimensionBound.lean:194): C;
* `Thm1550Statement E n 2 (n-2)` (`h1550`, Thm1550Full.lean:234): A;
* `Thm1560StaticStatement E n 2` (`h1560`, Thm1560Static.lean:224): A;
* `Thm1569Statement E n 2` (`h1569`, Thm1569SelfSimilar.lean:269): A;
* `SplitConeLimitStatementGen' E n (n-2) 1 2` (`hCone`, ConeLimitEngineConePrime.lean:41): C.

The level-`2` premises (`hCSR`, `h1528`, `h1550`, `h1560`, `h1569`, `hCone`) come after
`Δ = 2` / Proposition 16.1 in paper order and are not consumed below `Δ = 2`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Proposition 17.3 in dimension `n`, over its open premises only.** The six proved leaves
of `prop173StatementGen_frontier` are discharged. -/
theorem prop173StatementGen_frontier_closed {n : ℕ}
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E n)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hLim : CentredSplitStaticEntropyLimitStatementGen.{u} E n)
    (hStaged : NSplitConeLinkChartsStagedStatementGen'.{u} E n 3)
    (hCSR : CanonicalSplittingRegularity.{u} n 2)
    (h1528 : Thm1528NullSliceAEStatement.{u} E n 2)
    (h1550 : Thm1550Statement.{u} E n 2 (n - 2))
    (h1560 : Thm1560StaticStatement.{u} E n 2)
    (h1569 : Thm1569Statement.{u} E n 2)
    (hCone : SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2) :
    Prop173StatementGen.{u} E n :=
  prop173StatementGen_frontier lowDimensionRadiusTop (splitInteriorPoleNormalizationGen n)
    hFlatG hConeLimG (codimTwoHalfSpaceDegreeGen n) hLim (selectedFiberFloorReductionGen n)
    hStaged hCSR h1528 h1550 h1560 h1569 hCone (nSplitConeLinkCompletenessGen n)
    (negativeEntropyGapGen n)

end RicciFlow.Bamler.Structure
