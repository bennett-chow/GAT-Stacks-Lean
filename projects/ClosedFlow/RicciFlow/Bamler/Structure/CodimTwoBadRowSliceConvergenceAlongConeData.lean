/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceAlongProof
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceConeDataWorldlineLarge

/-! # The cone data at an age over the subsequential slice convergence

`codimTwoRegularSliceConeDataAtAge_of_alongWorldlineLarge` is
`codimTwoRegularSliceConeDataAtAge_of_worldlineLarge`
(`CodimTwoRegularSliceConeDataWorldlineLarge.lean`) with the tail slice convergence
`CodimTwoBadRowSliceConvergenceTailStatement` replaced by the subsequential
`CodimTwoBadRowSliceConvergenceAlongStatement`, which is all that
`codimTwoRegularSliceTdrrmAtAge_of_alongStatic` consumes (the tail statement entered
`codimTwoRegularSliceConeDataAtAge_of_worldline` only through
`codimTwoBadRowSliceConvergenceAlong_of_tail`).

`codimTwoRegularSliceConeDataAtAge_of_alongChildrenWorldlineLarge` composes it with
`codimTwoBadRowSliceConvergenceAlong_of_children`
(`CodimTwoBadRowSliceConvergenceAlongProof.lean`).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cone data over the subsequential slice convergence, the worldline completeness and
`RowSplitLarge`.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_alongWorldlineLarge {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n)
    (hW : CodimTwoRegularWorldlineCompleteStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tdrrm
    (codimTwoRegularSliceTdrrmAtAge_of_alongStatic hconv
      (codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
        codimTwoBadRowRegularScaleLimitCompact)
      (codimTwoBadRowRegularSliceNonemptyStatic_of_worldline hW)
      (codimTwoTdrrmQBoundGen_of_children
        (codimTwoTdrrmRowRadius_of_children codimTwoTdrrmRowEntropyFloor_ofRatio
          codimTwoTdrrmRowStatic_ofRatio (codimTwoTdrrmRowSplit_of_large hlarge))
        (codimTwoTdrrmBallCompact_of_children
          (codimTwoBadRowRegularScaleCompactness_of_children
            codimTwoBadRowRegularScaleSubconverge codimTwoBadRowRegularScaleLimitCompact)
          codimTwoBadRowSliceLimitUnique)))

/-- **The cone data over the two children of the subsequential slice convergence, the worldline
completeness and `RowSplitLarge`.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_alongChildrenWorldlineLarge {n : ℕ}
    (hpot : CodimTwoBadRowGluePotentialAlongStatement.{u} E n)
    (hmass : CodimTwoBadRowSliceMassAlongStatement.{u} E n)
    (hW : CodimTwoRegularWorldlineCompleteStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_alongWorldlineLarge
    (codimTwoBadRowSliceConvergenceAlong_of_children hpot hmass) hW hlarge

end RicciFlow.Bamler.Structure
