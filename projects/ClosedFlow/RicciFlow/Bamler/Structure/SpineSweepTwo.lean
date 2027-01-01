/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpineSweep
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabWorldlineChartSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeLimitSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarFlatSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarKernelProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreDriftProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabRowDriftFutureProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreLocateProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabRowsAlmostStaticProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideKernelW1Proof
import RicciFlow.Bamler.Structure.LimitRowRadiusW1PointCaptureProof
import RicciFlow.Bamler.Structure.LimitRowRadiusW1WindowBaseProof
import RicciFlow.Bamler.Structure.LimitRowRadiusW1WindowSurvivalChartSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarKernelConcentrationProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarKernelMassBallSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPStarContainmentProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalGenProof
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingGenProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentificationGenProof
import RicciFlow.Bamler.Structure.CentredLimitBallCaptureGenProof
import RicciFlow.Bamler.Structure.PastChartSliceFlowGenProof
import RicciFlow.Bamler.Structure.ParametricLinearFieldFlowProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkStepCaptureGenProof
import RicciFlow.Bamler.Structure.LimitRowWindowSameTimeStageCaptureProof
import RicciFlow.Bamler.Structure.CentredPoleCylinderSupBoundGenProof
import RicciFlow.Bamler.Structure.PoleInteriorHessianEstimateProof

/-! # Second assembly sweep of the general-`n` spine (job J165)

Bamler III, arXiv:2009.03243v2. Glue only, no new mathematics. Every leaf of J111's
`SpineSweepLeavesAt n` (`SpineSweep.lean`) is replaced by its proved theorem, or by the open
children of its newest committed `_of_children` closer (HEAD d3e01af964). The bundle
`SpineSweepTwoLeavesAt n` holds only the leaves still open; `spineSweepLeavesAt_of_two` rebuilds
J111's bundle, so every J111 consumer is inherited.

## Discharged since J111 (J111 leaf → closer)

* `locate` → `weakBckwdsDevWideSlabCentreLocate` (J113);
* `wc` → `weakBckwdsDevWideSlabWorldlineChart_of_children` (J107) over WC1 ⇐ FX, WC2 ⇐ SC (J132);
* `drift` → `weakBckwdsDevWideSlabCentreDrift_of_children` (J122) over D-K ⇐ SC + FX (J132) and
  D-R `weakBckwdsDevWideSlabRowDrift` (J143);
* `pwp` → `weakBckwdsDevNoExpansionCurvPastWidePotential'_of_leaves''` (J117): PW-R from PW-S,
  PW-W `…KernelW1_of_slabOnly` from PW-S, K′ `limitRowRadiusW1PointKernel'_of_windowChildren`
  over L1-W `limitRowRadiusW1WindowBase'` (J148) and L34-W `…SurvivalChart'_of_survival` (J161);
* `farConc` → `…FarKernelConcentration_of_massBall` (J112) over K1 `_of_children` (J120): K1-a
  ⇐ SC + FX (J132), K1-b `weakBckwdsDevFarPStarContainment` (J130);
* SC → `weakBckwdsDevStaticConeFarFlat_of_children` (J152); FX →
  `weakBckwdsDevStaticConeFarKernel_of_children` (J151);
* `claim` → `centredLimitCentreClaimGen` (J137); `split` →
  `centredLimitPastSplittingGen_of_kernelFloor centredBaseKernelFloorGen` (J159, J158);
  `cap` → `centredLimitBallCaptureGen` (J162); `coord` → `centredLimitWindowCoordinateGen'` (J158);
* `acont` → `pastSliceActionContinuityGen'_of_flowChildren` (J121) with F1 from F1a
  (`parametricLinearFieldFlow_of_euclid`, J136);
* `step` → `centredLimitWindowLinkStepCaptureGen_of_children` (J109) with 17-a
  `limitRowLinkSameTimeCapture` (J157);
* `sup` → `centredPoleCylinderSupBoundGen` (J126); `hess` → `poleInteriorHessianEstimate` (J115).

## Remaining open leaves (the fields of `SpineSweepTwoLeavesAt`)

hDevWA (`E = ℝⁿ`): SC-a `WeakBckwdsDevStaticConeFarChartCurvStatement`
(WeakBckwdsDevStaticConeFarFlatSplit:78), SC-P `WeakBckwdsDevPseudolocalFlatBallStatement` (:134),
KP `WeakBckwdsDevStaticConeFarKernelPersistStatement` (WeakBckwdsDevStaticConeFarKernelProof:75),
FC `WeakBckwdsDevStaticConeFarCoordStatement` (:106), T `LimitRowRadiusW1TransportStatement`
(LimitRowRadiusW1PointLimitSplit:77), G′ `LimitRowRadiusW1LimitRegularStatement'`
(WeakBckwdsDevWidePotentialRepair:153), L3-W `LimitRowRadiusW1WindowSurvivalStatement'`
(LimitRowRadiusW1WindowSurvivalChartSplit:284), and J111's `sliceChart`, `capRow`, `farCoord`,
`lipScalar`, `lipTrace`, `lipBracket`, `vol`, `kdTime`, `lapTime` (unchanged).

A (`E = ℝⁿ`, dimension `n`): `fib`, `tlim`, `tlin`, `acore`, `achart`, `par`, `orth`, `lip`,
`port`, `closed`, `level`, `cpt` (unchanged from J111), and the new children F1a
`ParametricLinearFieldFlowEuclidStatement` (ParametricLinearFieldFlowProof:48), F2
`PastChartSliceGradientChartC1StatementGen'` (PastChartSliceFlowGenProof:111), ChartCurve
`PastSliceActionChartCurveStatementGen'` (PastSliceActionContinuityGenProof:378) and 17-b
`LimitRowLinkBackwardShiftStatement` (CentredLimitWindowLinkStepCaptureGenProof:143). -/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **The open leaves of the general-`n` spine at dimension `n`** after the J165 sweep
(`E = ℝⁿ`). A conjunction of committed frozen leaf Props; nothing else. -/
structure SpineSweepTwoLeavesAt (n : ℕ) : Prop where
  scChartCurv : WeakBckwdsDevStaticConeFarChartCurvStatement.{u} (EuclideanSpace ℝ (Fin n))
  scPseudo : WeakBckwdsDevPseudolocalFlatBallStatement.{u} (EuclideanSpace ℝ (Fin n))
  fxPersist : WeakBckwdsDevStaticConeFarKernelPersistStatement.{u}
    (EuclideanSpace ℝ (Fin n))
  fxCoord : WeakBckwdsDevStaticConeFarCoordStatement.{u} (EuclideanSpace ℝ (Fin n))
  transport : LimitRowRadiusW1TransportStatement.{u} (EuclideanSpace ℝ (Fin n))
  limitRegular : LimitRowRadiusW1LimitRegularStatement'.{u} (EuclideanSpace ℝ (Fin n))
  windowSurvival : LimitRowRadiusW1WindowSurvivalStatement'.{u} (EuclideanSpace ℝ (Fin n))
  sliceChart : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u}
    (EuclideanSpace ℝ (Fin n))
  capRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} (EuclideanSpace ℝ (Fin n))
  farCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} (EuclideanSpace ℝ (Fin n))
  lipScalar : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} (EuclideanSpace ℝ (Fin n))
    (fun _ Z x s => Z.sliceScalarDefect x s)
  lipTrace : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} (EuclideanSpace ℝ (Fin n))
    (fun _ Z x s => Z.sliceTraceDefect x s)
  lipBracket : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} (EuclideanSpace ℝ (Fin n))
    (fun _ Z x s => Z.sliceBracketDefect x s)
  vol : LimitRowBackwardBallVolumeFloorStatement.{u} (EuclideanSpace ℝ (Fin n))
  kdTime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u}
    (EuclideanSpace ℝ (Fin n))
  lapTime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u}
    (EuclideanSpace ℝ (Fin n))
  fib : CentredLimitFiberSurvivalStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  tlim : CentredPastTiedLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n
  tlin : CentredPastTiedLinesStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n
  acore : PastSliceActionCoreStatementGen'.{u}
  flowEuclid : ParametricLinearFieldFlowEuclidStatement
  gradC1 : PastChartSliceGradientChartC1StatementGen'.{u}
  chartCurve : PastSliceActionChartCurveStatementGen'.{u}
  achart : PastSliceActionChartStatementGen'.{u}
  par : ParallelGradientTranslationStatementGen.{u}
  orth : OrthonormalGradientLipschitzStatementGen.{u}
  lip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  port : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u}
    (EuclideanSpace ℝ (Fin n)) n
  backShift : LimitRowLinkBackwardShiftStatement.{u} (EuclideanSpace ℝ (Fin n))
  closed : CentredLimitWindowFiberClosedStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  level : CentredLimitWindowLevelSurvivalStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  cpt : CentredLimitWindowFiberCompactStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n

namespace SpineSweepTwoLeavesAt

variable {n : ℕ}

/-- (SC) at `ℝⁿ` over SC-a and SC-P. -/
theorem staticConeFarFlat (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsDevStaticConeFarFlatStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsDevStaticConeFarFlat_of_children h.scChartCurv h.scPseudo

/-- (FX) at `ℝⁿ` over KP and FC. -/
theorem staticConeFarKernel (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsDevStaticConeFarKernelStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsDevStaticConeFarKernel_of_children h.fxPersist h.fxCoord

/-- J111's `wc` (WC) over WC1 ⇐ FX and WC2 ⇐ SC. -/
theorem worldlineChart (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsDevWideSlabWorldlineChartStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsDevWideSlabWorldlineChart_of_children
    (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone h.staticConeFarKernel)
    (weakBckwdsDevWideSlabFarChart_of_staticCone h.staticConeFarFlat)

/-- J111's `drift` over D-K ⇐ SC + FX and the proved D-R. -/
theorem centreDrift (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsDevWideSlabCentreDriftStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsDevWideSlabCentreDrift_of_children
    (weakBckwdsDevWideSlabCentreCurv_of_staticCone h.staticConeFarFlat h.staticConeFarKernel)
    weakBckwdsDevWideSlabRowDrift

/-- PW-S at `ℝⁿ` (Cap-L proved). -/
theorem wideSlab (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep h.worldlineChart h.centreDrift
    weakBckwdsDevWideSlabCentreLocate

/-- J111's `pwp` (PW-P) over PW-R, PW-W (both from PW-S), T, K′ and G′; K′ over the proved
L1-W and L34-W ⇐ L3-W. -/
theorem widePotential (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsDevNoExpansionCurvPastWidePotential'_of_leaves''
    (weakBckwdsDevNoExpansionCurvPastWideRadius_of_slab h.wideSlab)
    (weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slabOnly h.wideSlab) h.transport
    (limitRowRadiusW1PointKernel'_of_windowChildren limitRowRadiusW1WindowBase'
      (limitRowRadiusW1WindowSurvivalChart'_of_survival h.windowSurvival))
    h.limitRegular

/-- J111's `farConc` over K1 = K1-a (⇐ SC + FX) and the proved K1-b. -/
theorem farKernelConcentration (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
    (weakBckwdsDevFarKernelMassBall_of_children
      (weakBckwdsDevFarKernelFlatBall_of_staticCone h.staticConeFarFlat h.staticConeFarKernel)
      weakBckwdsDevFarPStarContainment)

/-- J111's `acont` (S3′-b Gen) over F1a, F2 and ChartCurve. -/
theorem actionContinuity (h : SpineSweepTwoLeavesAt.{u} n) :
    PastSliceActionContinuityStatementGen'.{u} :=
  pastSliceActionContinuityGen'_of_flowChildren (parametricLinearFieldFlow_of_euclid h.flowEuclid)
    h.gradC1 h.chartCurve

end SpineSweepTwoLeavesAt

/-- **J111's leaf bundle from the J165 bundle**: every J111 consumer is inherited. -/
theorem spineSweepLeavesAt_of_two {n : ℕ} (h : SpineSweepTwoLeavesAt.{u} n) :
    SpineSweepLeavesAt.{u} n where
  wc := h.worldlineChart
  drift := h.centreDrift
  locate := weakBckwdsDevWideSlabCentreLocate
  pwp := h.widePotential
  sliceChart := h.sliceChart
  capRow := h.capRow
  farConc := h.farKernelConcentration
  farCoord := h.farCoord
  lipScalar := h.lipScalar
  lipTrace := h.lipTrace
  lipBracket := h.lipBracket
  vol := h.vol
  kdTime := h.kdTime
  lapTime := h.lapTime
  claim := centredLimitCentreClaimGen
  split := centredLimitPastSplittingGen_of_kernelFloor centredBaseKernelFloorGen
  cap := centredLimitBallCaptureGen n
  fib := h.fib
  coord := centredLimitWindowCoordinateGen'
  tlim := h.tlim
  tlin := h.tlin
  acore := h.acore
  acont := h.actionContinuity
  achart := h.achart
  par := h.par
  orth := h.orth
  lip := h.lip
  port := h.port
  step := centredLimitWindowLinkStepCaptureGen_of_children limitRowLinkSameTimeCapture
    h.backShift n
  closed := h.closed
  level := h.level
  cpt := h.cpt
  sup := centredPoleCylinderSupBoundGen n
  hess := poleInteriorHessianEstimate

namespace SpineSweepTwoLeavesAt

variable {n : ℕ}

/-- hDevWA at `ℝⁿ` from the J165 leaves. -/
theorem devWA (h : SpineSweepTwoLeavesAt.{u} n) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  (spineSweepLeavesAt_of_two h).devWA

/-- The past curvature decay (A child 1) at `ℝⁿ` from the J165 leaves. -/
theorem decay (h : SpineSweepTwoLeavesAt.{u} n) :
    CentredPastCurvatureDecayStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  (spineSweepLeavesAt_of_two h).decay

/-- **A (`CentredPastFlatChartsStatementGen`) at `ℝⁿ`** from the J165 leaves. -/
theorem pastFlatCharts (h : SpineSweepTwoLeavesAt.{u} n) :
    CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  (spineSweepLeavesAt_of_two h).pastFlatCharts

end SpineSweepTwoLeavesAt

/-- **hLim-Gen at `ℝⁿ` over the J165 leaves.** -/
theorem hLimGen_of_sweepTwo_at {n : ℕ} (h : SpineSweepTwoLeavesAt.{u} n) :
    CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  hLimGen_of_sweep_at (spineSweepLeavesAt_of_two h)

/-- **hLim-Gen for every `n ≥ 2` over the J165 leaves.** -/
theorem hLimGen_of_sweepTwo (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{u} n) :
    ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  hLimGen_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

/-- **CSR`(n, 3)` in every dimension over the J165 leaves.** -/
theorem canonicalSplittingRegularityThree_of_sweepTwo
    (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{u} n) :
    ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3 :=
  canonicalSplittingRegularityThree_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

/-- **CSR`(n, 4)` in every dimension over the J165 leaves.** -/
theorem canonicalSplittingRegularityFour_of_sweepTwo
    (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{0} n) :
    CanonicalSplittingRegularityFourStatement :=
  canonicalSplittingRegularityFour_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

/-- **Box #2, Bamler III Addendum 2.7**, over the J165 leaves. -/
theorem bamStruct_add_2_7_of_sweepTwo (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

/-- **Box #3, Bamler III Theorem 2.10**, over the J165 leaves. -/
theorem bamStruct_thm_2_10_of_sweepTwo (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

/-- **Box #4, Bamler III Theorem 2.11**, over the J165 leaves. -/
theorem bamStruct_thm_2_11_of_sweepTwo (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

/-- **Box #6, Bamler III Theorem 2.5 (`ℛ ⊆ ℛ*`)**, over the J165 leaves. -/
theorem bamStruct_thm_2_5_of_sweepTwo (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

/-- **Box #8, Bamler III Theorem 2.4(b)**, over the J165 leaves. -/
theorem bamStruct_thm_2_4b_of_sweepTwo (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_sweep fun n hn => spineSweepLeavesAt_of_two (h n hn)

end RicciFlow.Bamler.Structure
