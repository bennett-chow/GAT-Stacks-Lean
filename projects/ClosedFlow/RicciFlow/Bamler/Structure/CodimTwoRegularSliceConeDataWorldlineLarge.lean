/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRatioAdapters
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularSliceNonemptyDenseConeData
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowSplitLargeProof
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoGenAlong

/-! # The cone data and `hConeLimG` over the remaining open Lane C leaves

The row entropy floor, static and split leaves follow from the Ratio adapters (with
`RowSplitLarge` as the only open input of the split), and the regular-slice nonemptiness comes
from the dense regular times over `CodimTwoRegularWorldlineCompleteStatementGen` (NotFull and
the compact capture are not used). So the cone data rests on the slice tail, the worldline
completeness and `RowSplitLarge`; `hConeLimG` adds the four same-chart transfers.

SUPERSEDED: after A's repair of line 5826, the route uses
`CodimTwoConeSliceLimitForwardReach.lean` (`codimTwoConeSliceLimitGen_of_forwardReachLarge`),
which replaces the worldline completeness by A's forward reach and the weak left identity.
These declarations are kept for reference only.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cone data over the slice tail, the worldline completeness and `RowSplitLarge`.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_worldlineLarge {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hW : CodimTwoRegularWorldlineCompleteStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_worldline hconv hW codimTwoTdrrmRowEntropyFloor_ofRatio
    codimTwoTdrrmRowStatic_ofRatio (codimTwoTdrrmRowSplit_of_large hlarge)

/-- **`hConeLimG` over the remaining open Lane C leaves.** -/
theorem codimTwoConeSliceLimitGen_of_worldlineLarge [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hW : CodimTwoRegularWorldlineCompleteStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_openLeaves hconv
    (codimTwoRegularSliceConeDataAtAge_of_worldlineLarge hconv hW hlarge) hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
