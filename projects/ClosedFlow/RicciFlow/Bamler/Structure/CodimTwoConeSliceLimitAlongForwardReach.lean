/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitForwardReach
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceAlongProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTailParent

/-! # The cone data over the subsequential slice convergence and the forward reach

Add-only siblings of `CodimTwoConeSliceLimitForwardReach.lean`. The cone data uses only the
subsequential slice convergence `CodimTwoBadRowSliceConvergenceAlongStatement`, now proved over
its two `κ`-general children (`codimTwoBadRowSliceConvergenceAlong_of_children`), so the slice
tail and Lane B's `LimitRowSpacetimeWholeSequenceStatement'` leave the cone data. They remain
only in `hSlice` (`codimTwoRegularSliceAtAge_of_tailChildren`).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cone data over the subsequential slice convergence, the forward reach, the weak left
identity and `RowSplitLarge`.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_alongForwardReach {n : ℕ}
    (hAlong : CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n)
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tdrrm
    (codimTwoRegularSliceTdrrmAtAge_of_alongStatic hAlong
      (codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
        codimTwoBadRowRegularScaleLimitCompact)
      (codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach hweak hreach)
      (codimTwoTdrrmQBoundGen_of_children
        (codimTwoTdrrmRowRadius_of_children codimTwoTdrrmRowEntropyFloor_ofRatio
          codimTwoTdrrmRowStatic_ofRatio (codimTwoTdrrmRowSplit_of_large hlarge))
        (codimTwoTdrrmBallCompact_of_children
          (codimTwoBadRowRegularScaleCompactness_of_children
            codimTwoBadRowRegularScaleSubconverge codimTwoBadRowRegularScaleLimitCompact)
          codimTwoBadRowSliceLimitUnique)))

/-- **`hConeLimG` over `hSlice`, the Along children, the forward reach and the open leaves.** -/
theorem codimTwoConeSliceLimitGen_of_sliceAlongForwardReach [NeZero (Module.finrank ℝ E)]
    {n : ℕ}
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hpot : CodimTwoBadRowGluePotentialAlongStatement.{u} E n)
    (hmass : CodimTwoBadRowSliceMassAlongStatement.{u} E n)
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_frontier limitRowSpacetimeGlueAlong limitRowSpacetimeWholeSequence
    limitRowAlongCapture chartKernelNashLocalU hSlice
    (codimTwoRegularSliceConeDataAtAge_of_alongForwardReach
      (codimTwoBadRowSliceConvergenceAlong_of_children hpot hmass) hweak hreach hlarge)
    (splitRadialConeStructure n) hCoord hRadT hMet hExh

/-- **`hConeLimG` over the current open leaves**: `hSlice` through B's whole-sequence
statement and the tail children, the cone data through the Along children. -/
theorem codimTwoConeSliceLimitGen_of_currentLeaves [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hwhole : LimitRowSpacetimeWholeSequenceStatement'.{u} E)
    (hfloor : LimitRowConvergentPointFloorStatement.{u} E)
    (hpotT : CodimTwoBadRowGluePotentialStatement.{u} E n)
    (hmassT : CodimTwoBadRowGlueMassStatement.{u} E n)
    (hpot : CodimTwoBadRowGluePotentialAlongStatement.{u} E n)
    (hmass : CodimTwoBadRowSliceMassAlongStatement.{u} E n)
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_sliceAlongForwardReach
    (codimTwoRegularSliceAtAge_of_tailChildren hwhole hfloor hpotT hmassT) hpot hmass hweak
    hreach hlarge hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
