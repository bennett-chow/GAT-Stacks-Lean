/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenAssembly
import RicciFlow.Bamler.Structure.Thm1550LineChainRuleSplit
import RicciFlow.Bamler.Structure.Thm1550LineLeavesProof3
import RicciFlow.Bamler.Structure.Thm1550LineEntropyTailProof
import RicciFlow.Bamler.Structure.Thm1550LineTruncSlopeDerivProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceKernelWindowProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceMassVolumeProof
import RicciFlow.Bamler.Structure.Thm1550LineSliceDerivBoundProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopOpen
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusAlongSelectionProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialStaticPrimeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialSplitSmallConcentration
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalSeqSplit
import RicciFlow.Bamler.Structure.LimitRowConvergentRadiusFloorAlongProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialDerivSmallAtRegularSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlongSplitSqEquicontProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSplitSupProof
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorPaperSliceLimitProof

/-! # Theorem 15.50 (v) and the charts-develop child over their open leaves

Bamler III, arXiv:2009.03243v2. Bookkeeping only: every proved leaf is plugged in, and each
headline is stated over its remaining open children. No new mathematics.

## Theorem 15.50 (v)

`thm1550EntropyLineConstancy_of_truncSlope` is conditional on
`Thm1550LineTruncSlopeDerivStatement` alone. `thm1550EntropyLineConstancy_of_openLeaves` refines
that leaf to `Thm1550LineSliceContinuityStatement` and `Thm1550LineSliceGreenBoundStatement`
(children (a) and (b) of the slice derivative bound; the cut-gradient pairing (c), the kernel
window and the mass-volume child are the proved ones). Child (a) stays a binder because
`Thm1550LineSliceContinuityProof.lean` did not compile in this checkout (an error at its line
301), so it is not imported.

The chain rule, the TruncSlice, DeltaSlice, Delta and |entropy|-slice measurability leaves and
the entropy tail are the proved `thm1550LineKernelChainRule`, `thm1550LineTruncSliceMeasurable`,
`thm1550LineDeltaSliceMeasurable`, `thm1550LineDeltaMeasurable`,
`thm1550LineAbsEntSliceMeasurable` and `thm1550LineEntropyTail` (the Delta, |entropy| and tail
leaves enter through `thm1550LineEntropyIntegrable_of_tail`).

## The charts-develop child

`weakBckwdsDevChartsDevelop_of_openLeaves` is conditional on `Thm1560KernelIdentityStatement`,
`WeakBckwdsDevRowRadialLocalSeqTimeStatement'`, `WeakBckwdsDevRowRadialLocalSeqSpaceStatement'`,
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'`,
`WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'` and the evolved-charts child (3B)
`WeakBckwdsDevEvolvedChartsStatement`. The curvature-radius floor along converging families
(`limitRowConvergentRadiusFloorAlong`), the split sup bound (`weakBckwdsDevSplitSup`), the
heat-chart gradient (`limitRowHeatChartGrad`), the static child (`weakBckwdsDevRowRadialStatic'`)
and the along-selection (`thm1560SlabRadiusAlongSelection`) are proved and plugged in.
LocalLower′ comes from `weakBckwdsDevRowRadialLocalLower'_of_timeSpace` and DerivSmallAtRegular′
from `weakBckwdsDevRowRadialDerivSmallAtRegular'_of_defects`.

*Route.* In `weakBckwdsDevForwardSlab_of_posQAlong2` the children b1 and b2 of (3A) are used
only through `weakBckwdsDevCaptureStaticPersistence'_of_children hK hb1 hb2`. The unprimed b1
(`WeakBckwdsDevSliceRadiusFloorPosQStatement`) is reached from b1-i′ only over
`Thm1560SlabRadiusFamilyFloorStatement`, which is not proved. We therefore produce the static
persistence directly by `weakBckwdsDevCaptureStaticPersistence'_of_rowFloor'_drift''` (the
along-selection route) and assemble (3A) by the same `weakBckwdsDevForwardSlab_of_sliceChildren''`
call; b1 and b2 never appear as binders.

*Why (3B) is a binder.* (3B) is closed with no hypotheses by
`weakBckwdsDevEvolvedCharts_of_varyingTarget weakBckwdsDevVaryingTargetTransfer`, but
`WeakBckwdsDevEvolvedChartsOpen` imports `ConeLimitRadialDefects`, and the (3A) chain imports
`SpacetimeLipschitzSmoothingProof`; both declare `mvfderiv_congr_of_eventuallyEq`, so the two
cannot be imported into one module. The same clash (through `WeakBckwdsDevPrimeFilled`) blocks
`weakBckwdsFlatDevelopmentWA_of_open'` here. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Theorem 15.50 (v) -/

/-- **`Thm1550LineTruncSlopeDerivStatement` over the continuity and Green bound children**,
conditional on `Thm1550LineSliceContinuityStatement` and `Thm1550LineSliceGreenBoundStatement`;
the kernel window, cut-gradient pairing and mass-volume children are the proved ones. -/
theorem thm1550LineTruncSlopeDeriv_of_continuity_greenBound {k : ℕ}
    (hA : Thm1550LineSliceContinuityStatement.{u} E k)
    (hG : Thm1550LineSliceGreenBoundStatement.{u} E k) :
    Thm1550LineTruncSlopeDerivStatement.{u} E k :=
  thm1550LineTruncSlopeDeriv_of_children thm1550LineSliceKernelWindow
    (thm1550LineSliceDerivBound_of_two_children k hA hG)
    thm1550LineSliceMassVolume

/-- **Theorem 15.50 (v) over TruncSlopeDeriv**, conditional on
`Thm1550LineTruncSlopeDerivStatement`; all other line leaves, including the entropy tail, are
the proved ones. -/
theorem thm1550EntropyLineConstancy_of_truncSlope {n Δ k : ℕ}
    (hSD : Thm1550LineTruncSlopeDerivStatement.{u} E k) :
    Thm1550EntropyLineConstancyStatement.{u} E n Δ k :=
  thm1550EntropyLineConstancy_of_lineLeaves (thm1550LineTruncSliceMeasurable k)
    (thm1550LineDeltaSliceMeasurable k)
    (thm1550LineEntropyIntegrable_of_tail thm1550LineEntropyTail)
    thm1550LineKernelChainRule hSD

/-- **Theorem 15.50 (v) over its open leaves**, conditional on
`Thm1550LineSliceContinuityStatement` and `Thm1550LineSliceGreenBoundStatement`. -/
theorem thm1550EntropyLineConstancy_of_openLeaves {n Δ k : ℕ}
    (hA : Thm1550LineSliceContinuityStatement.{u} E k)
    (hG : Thm1550LineSliceGreenBoundStatement.{u} E k) :
    Thm1550EntropyLineConstancyStatement.{u} E n Δ k :=
  thm1550EntropyLineConstancy_of_truncSlope
    (thm1550LineTruncSlopeDeriv_of_continuity_greenBound hA hG)

/-! ## The charts-develop child -/

/-- **b1-i′ over the time and space children of LocalLower′**, conditional on
`WeakBckwdsDevRowRadialLocalSeqTimeStatement'` and `WeakBckwdsDevRowRadialLocalSeqSpaceStatement'`;
the static child and the radius floor along converging families are the proved ones. -/
theorem weakBckwdsDevRowRadialRadiusFloor'_of_timeSpace
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E) :
    WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E :=
  weakBckwdsDevRowRadialRadiusFloor'_of_children (weakBckwdsDevRowRadialStatic' E)
    (weakBckwdsDevRowRadialSplitSmall'_of_floor_lower (limitRowConvergentRadiusFloorAlong E)
      (weakBckwdsDevRowRadialLocalLower'_of_timeSpace hT hX))

/-- **The band child, proved**: from the proved split sup bound and heat-chart gradient. -/
theorem weakBckwdsDevCaptureHitBand : WeakBckwdsDevCaptureHitBandStatement.{u} E :=
  weakBckwdsDevCaptureHitBand_of_splitSupGrad weakBckwdsDevSplitSup limitRowHeatChartGrad

/-- **The static persistence 3b′-S′ over its open leaves**, conditional on
`Thm1560KernelIdentityStatement`, `WeakBckwdsDevRowRadialLocalSeqTimeStatement'`,
`WeakBckwdsDevRowRadialLocalSeqSpaceStatement'`,
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'` and
`WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'`. -/
theorem weakBckwdsDevCaptureStaticPersistence'_of_openLeaves
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E)
    (hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E)
    (hSL : WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E :=
  weakBckwdsDevCaptureStaticPersistence'_of_rowFloor'_drift'' hK
    (weakBckwdsDevRowRadialRadiusFloor'_of_timeSpace hT hX)
    (weakBckwdsDevRowRadialDrift'_of_derivSmall
      (weakBckwdsDevRowRadialDerivSmallAtRegular'_of_defects hKD hSL))

/-- **The forward slab (3A) over its open leaves**, conditional on
`Thm1560KernelIdentityStatement`, `WeakBckwdsDevRowRadialLocalSeqTimeStatement'`,
`WeakBckwdsDevRowRadialLocalSeqSpaceStatement'`,
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'` and
`WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'`. -/
theorem weakBckwdsDevForwardSlab_of_openLeaves
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E)
    (hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E)
    (hSL : WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E :=
  weakBckwdsDevForwardSlab_of_sliceChildren'' weakBckwdsDevFlatLimitCharts
    weakBckwdsDevAnchorPaperSliceLimit
    (weakBckwdsDevForwardSlabCapture''_of_posQ
      (weakBckwdsDevCaptureSliceAnchorPosQ''_of_band weakBckwdsDevCaptureHitBand)
      (weakBckwdsDevCaptureStaticPersistence'_of_openLeaves hK hT hX hKD hSL))
    weakBckwdsDevForwardSlabFinalWindow

/-- **The charts-develop child over its open leaves**, conditional on
`Thm1560KernelIdentityStatement`, `WeakBckwdsDevRowRadialLocalSeqTimeStatement'`,
`WeakBckwdsDevRowRadialLocalSeqSpaceStatement'`,
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'`,
`WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'` and the evolved-charts child
`WeakBckwdsDevEvolvedChartsStatement` (3B). -/
theorem weakBckwdsDevChartsDevelop_of_openLeaves
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E)
    (hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E)
    (hSL : WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E)
    (hB : WeakBckwdsDevEvolvedChartsStatement.{u} E) :
    WeakBckwdsDevChartsDevelopStatement.{u} E :=
  weakBckwdsDevChartsDevelop_of_slab_evolved
    (weakBckwdsDevForwardSlab_of_openLeaves hK hT hX hKD hSL) hB

end RicciFlow.Bamler.Structure
