/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquationAssembly
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarFourProof
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitFourProof

/-! # Cor 17.2 frontier inputs with the Gaussian core discharged

Lane C proved `chartBlowupRescaledControl : ChartBlowupRescaledControlStatement` and
`chartKernelNashLocalU : ChartKernelNashLocalStatementU` outright
(`ChartBlowupRescaledEquationAssembly.lean`). This file adds siblings of `hFlatG` and
`hConeLimG` (add-only) with those binders discharged.
-/

set_option autoImplicit false
namespace RicciFlow.Bamler.Structure

/-- **`hFlatG` over the glue child alone**: `codimTwoFlatLimitScalarFour_of_along_rescaledControl`
with the rescaled-control binder discharged by `chartBlowupRescaledControl`. -/
theorem codimTwoFlatLimitScalarFour_of_along
    (hA : LimitRowSmoothConvergenceAlongStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4 :=
  codimTwoFlatLimitScalarFour_of_along_rescaledControl hA chartBlowupRescaledControl

/-- **`hConeLimG` without the chart-kernel Nash binder**:
`codimTwoConeSliceLimitGen_four_frontier` with `hK` discharged by `chartKernelNashLocalU`. -/
theorem codimTwoConeSliceLimitGen_four_frontier'
    (hG : LimitRowSpacetimeGlueAlongStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hW : LimitRowSpacetimeWholeSequenceStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCap : LimitRowAlongCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hCone : SplitRadialConeStructureStatement.{0} 4)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{0}
      (EuclideanSpace ℝ (Fin 4)) 4) :
    CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4 :=
  codimTwoConeSliceLimitGen_four_frontier hG hW hCap chartKernelNashLocalU hSlice hData hCone
    hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
