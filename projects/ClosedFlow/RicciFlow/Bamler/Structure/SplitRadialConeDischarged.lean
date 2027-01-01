/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplitRadialConeStructure
import RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitAtAgeProof
import RicciFlow.Bamler.Structure.Cor172FrontierGaussianClosed

/-! # Consumers of the cone theorem with `hCone` discharged

Lane C proved `splitRadialConeStructure n : SplitRadialConeStructureStatement n`
(ef77f75a05). These add-only siblings remove the `hCone` / `hB` binder from the A consumers. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The at-age slice cone limit over the regular-slice cone data alone. -/
theorem codimTwoSliceConeLimitAtAgeGen_closed {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n) :
    CodimTwoSliceConeLimitAtAgeStatementGen.{u} E n :=
  codimTwoSliceConeLimitAtAgeGen_of_children hA (splitRadialConeStructure n)

/-- The at-age radial cone charts over the regular-slice cone data alone. -/
theorem codimTwoConeRadialChartsAtAgeGen_closed {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n) :
    CodimTwoConeRadialChartsAtAgeStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeGen_of_children hA (splitRadialConeStructure n)

/-- **`hConeLimG` without `hK` and `hCone`**: `codimTwoConeSliceLimitGen_four_frontier'`
with the cone theorem discharged. -/
theorem codimTwoConeSliceLimitGen_four_frontier''
    (hG : LimitRowSpacetimeGlueAlongStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hW : LimitRowSpacetimeWholeSequenceStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCap : LimitRowAlongCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{0}
      (EuclideanSpace ℝ (Fin 4)) 4) :
    CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4 :=
  codimTwoConeSliceLimitGen_four_frontier' hG hW hCap hSlice hData
    (splitRadialConeStructure 4) hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
