/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Cor172Chain
import RicciFlow.Bamler.Structure.ConeChartsBootstrapClosed
import RicciFlow.Bamler.Structure.Prop171TransportProof
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGenClosed

/-! # The Cor 17.2 chain with every proved frontier input discharged

Siblings of the three frontier theorems of `Cor172Chain.lean`, with the proved inputs plugged
in:

* `hBoot` ← `coneChartsOfWorkingAssumptionThree_closed` (B, 116dedc1dd);
* `hTransport` ← `prop171CanonicalTransport 4`;
* `hDegG` ← `codimTwoHalfSpaceDegreeGen 4`;
* `hFlatG` ← `codimTwoFlatLimitScalarGen` (at `n = 4`, `2 ≤ 4`).

The remaining hypotheses are exactly the open Cor 17.2 frontier: `hConeLimG` (C), `hLim`,
`hCharts` and (for `CanonicalSplittingRegularityFourStatement`) `hOther` (A).
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **Prop 17.1 at `n = 4`** over `hConeLimG`, `hLim` and `hCharts` only. -/
theorem prop171Gen_four_frontier_closed
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{u} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{u} 4 :=
  prop171Gen_four_frontier (prop171CanonicalTransport 4) coneChartsOfWorkingAssumptionThree_closed
    (codimTwoFlatLimitScalarGen (by norm_num)) hConeLimG (codimTwoHalfSpaceDegreeGen 4) hLim hCharts

/-- **`CanonicalSplittingRegularity 4 4`** over `hConeLimG`, `hLim` and `hCharts` only. -/
theorem canonicalSplittingRegularity_four_four_frontier_closed
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{u} (EuclideanSpace ℝ (Fin 4))) :
    CanonicalSplittingRegularity.{u} 4 4 :=
  cor172Gen_of_prop171Gen (prop171Gen_four_frontier_closed hConeLimG hLim hCharts)

/-- **`CanonicalSplittingRegularityFourStatement`** over the four open frontier leaves
`hConeLimG`, `hLim`, `hCharts` and `hOther`. -/
theorem canonicalSplittingRegularityFour_frontier_closed
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    CanonicalSplittingRegularityFourStatement :=
  canonicalSplittingRegularityFour_frontier (prop171CanonicalTransport 4)
    coneChartsOfWorkingAssumptionThree_closed (codimTwoFlatLimitScalarGen (by norm_num))
    hConeLimG (codimTwoHalfSpaceDegreeGen 4) hLim hCharts hOther

end RicciFlow.Bamler.Structure
