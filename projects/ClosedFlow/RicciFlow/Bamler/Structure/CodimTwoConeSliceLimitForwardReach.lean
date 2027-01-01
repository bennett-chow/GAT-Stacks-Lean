/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceConeDataWorldlineLarge
import RicciFlow.Bamler.Structure.CodimTwoWorldlineEndpointReplacement

/-! # The cone data and `hConeLimG` over the forward reach

Add-only siblings of `CodimTwoRegularSliceConeDataWorldlineLarge.lean` after A's repair of
Bamler III line 5826 (`codimTwoRegularSliceConeDataAtAge_of_forwardReach`): the worldline
completeness `CodimTwoRegularWorldlineCompleteStatementGen` is replaced by A's forward reach
`CodimTwoWorldlineForwardReachStatementGen` and the weak left kernel identity
`Thm1560KernelWeakLeftStatement` (Theorem 15.60). The row leaves come from the Ratio adapters,
with `RowSplitLarge` as the only open input of the split.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cone data over the slice tail, the forward reach, the weak left identity and
`RowSplitLarge`.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_forwardReachLarge {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_forwardReach hconv hweak hreach
    codimTwoTdrrmRowEntropyFloor_ofRatio codimTwoTdrrmRowStatic_ofRatio
    (codimTwoTdrrmRowSplit_of_large hlarge)

/-- **`hConeLimG` over the forward reach** and the remaining open leaves. -/
theorem codimTwoConeSliceLimitGen_of_forwardReachLarge [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_openLeaves hconv
    (codimTwoRegularSliceConeDataAtAge_of_forwardReachLarge hconv hweak hreach hlarge)
    hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
