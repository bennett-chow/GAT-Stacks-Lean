/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpineOverThreeLeaves
import RicciFlow.Bamler.Structure.CentredForwardHeatDefectGenProof
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.NearlyFlatExpChartsGenSplit
import RicciFlow.Bamler.Structure.PastWindowOfSliceGenProof
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit
import RicciFlow.Bamler.Structure.CentredPoleForwardEntropyGenProof
import RicciFlow.Bamler.Structure.CentredLimitPastRicciFlatGenProof
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentGenSplit
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowGradientLinesGenSplit
import RicciFlow.Bamler.Structure.PastSplittingActionGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberConstancyGenSplit
import RicciFlow.Bamler.Structure.PastSliceEntropyShiftGenProof
import RicciFlow.Bamler.Structure.CentredPastLinearCoordinatesGenSplit
import RicciFlow.Bamler.Structure.CentredPastSliceJetBoundsGenProof
import RicciFlow.Bamler.Structure.CentredPastSliceHessianDecayGenProof
import RicciFlow.Bamler.Structure.CentredPastSliceGramGenProof
import RicciFlow.Bamler.Structure.CentredPastPoleValueGenSplit
import RicciFlow.Bamler.Structure.CentredPolePastLaplacianBoundGenSplit
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWARebind
import RicciFlow.Bamler.Structure.LimitRowKernelJetChartBallProof
import RicciFlow.Bamler.Structure.LimitRowHeatChartReadGradProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreExistsProof
import RicciFlow.Bamler.Structure.WideSlabChartRecentreProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreW1Proof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabFlatCentreSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCaptureProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideSlabSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideRadiusProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWidePotentialProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowGaussianCentreProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceKernelMassFloorProof

/-! # Assembly sweep of the general-`n` spine (job J111)

Bamler III, arXiv:2009.03243v2. Glue only, no new mathematics. The spine of
`SpineOverThreeLeaves.lean` (J50) rests on A `CentredPastFlatChartsStatementGen`,
C `CentredForwardCoordinatesStatementGen` and hDevWA `WeakBckwdsFlatDevelopmentWAStatement`.
Both open trees were walked top-down over committed closers (HEAD 83455b3cff); every proved
node is plugged in below, and each open binder is pushed down to the children named by the
job that split it.

## Discharged here (leaf → discharged by)

* spine C → `centredForwardCoordinatesGen` (J61);
* hDevWA `hKerBall` → `limitRowKernelJetChartBall` (J28);
* hDevWA `hHeatJet` → `limitRowHeatJetOnCompact` (J65);
* hDevWA `hCurvPastRad` → `weakBckwdsDevNoExpansionCurvPastRadius_of_slab` over PW-S;
* hDevWA `hCurvPastPot` → `…CurvPastPotential_of_widePotential` over PW-P;
* hDevWA `hCurvBallIG` → `…CurvBallInitialGeometry_of_children` over SliceChart, PW-S, PW-P;
* hDevWA `hCapPot` → `…CapturePotential_of_widePotential` over PW-P;
* hDevWA `hFarPot` → `…FarPotentialLower_of_concentration` (J103);
* hDevWA `hMass` → `weakBckwdsDevRowSliceKernelMassFloor'_of_volume` (J33);
* PW-S → `weakBckwdsDevWideSlabCentreExists` (J85), RC (J98), `_of_drift`, `_of_locate` (J94);
* A children (2), (3), (4), A2a, A2b, A2c → J54, J53, J75 (`_of_decay`), J69, J77, J87;
* decay children (1), (4) → `centredPoleForwardEntropyGen` (J79), `_of_claim` (J84);
* κ1a and S3′-(d) → inside `_of_openChildren` (J99) and `_of_core_continuity_chart` (J106).

## Remaining open leaves (the fields of `SpineSweepLeavesAt`)

hDevWA side (`E = ℝⁿ`), leaf → file:line, status:

* `WeakBckwdsDevWideSlabWorldlineChartStatement` → WeakBckwdsDevWideSlabCentreFlatSplit:120,
  open (J107);
* `WeakBckwdsDevWideSlabCentreDriftStatement` → WeakBckwdsDevWideSlabCentreW1Proof:78,
  open (J107);
* `WeakBckwdsDevWideSlabCentreLocateStatement` → WeakBckwdsDevWideSlabCaptureProof:102,
  open (Cap-L of J94);
* PW-P `WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement` →
  WeakBckwdsDevNoExpansionCurvPastWideProof, open: LR-P (K) parked (J86), repair J100;
* `WeakBckwdsDevNoExpansionCurvBallSliceChartStatement` →
  WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof:83, open;
* `WeakBckwdsDevNoExpansionCaptureSingularRowStatement` →
  WeakBckwdsDevNoExpansionCaptureProof:131, open;
* `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement` →
  WeakBckwdsDevNoExpansionFarPotentialLowerProof:76, open (J112);
* `WeakBckwdsDevNoExpansionFarCoordBoundStatement` → WeakBckwdsDevNoExpansionFarRowProof:110,
  open;
* `WeakBckwdsDevRowSliceQuantityLocalLipStatement'` (three defects) →
  WeakBckwdsDevRowSliceQuantityOfLocal:99, open;
* `LimitRowBackwardBallVolumeFloorStatement` → WeakBckwdsDevRowSliceKernelMassFloorProof:93,
  open;
* `WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'` →
  WeakBckwdsDevRowRadialKernelDefectSliceTimeSplit:121, open;
* `WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'` →
  WeakBckwdsDevRowSplitLapSliceTimeSplit:142, open.

A side (`E = ℝⁿ`, dimension `n`), leaf → file:line, status:

* `CentredLimitCentreClaimStatementGen` → CentredPastCurvatureDecayGenSplit:225, open (port);
* `CentredLimitPastSplittingStatementGen` → CentredPastCurvatureDecayGenSplit:256, open (port);
* `CentredLimitBallCaptureStatementGen` → CentredPastCurvatureDecayGenSplit:365, open (port);
* `CentredLimitFiberSurvivalStatementGen` → CentredLimitFlatComponentGenSplit:114, open (port);
* `CentredLimitWindowCoordinateStatementGen'` → CentredLimitFlatTranslationSliceGenSplit:182,
  open (port);
* `ParallelGradientTranslationStatementGen` → CentredLimitFlatTranslationSliceGenSplit:267,
  open (port);
* `OrthonormalGradientLipschitzStatementGen` → CentredLimitFlatTranslationSliceGenSplit:291,
  open (port);
* `CentredLimitWindowFiberCompactStatementGen'` → CentredLimitFlatTranslationSliceGenSplit:416,
  open (port);
* `CentredPastTiedLimitStatementGen'` → CentredLimitWindowGradientLinesGenSplit:457,
  open (port);
* `CentredPastTiedLinesStatementGen'` → CentredLimitWindowGradientLinesGenSplit:492, open;
* `PastSliceActionCoreStatementGen'` → PastSplittingActionGenSplit:123, open (port);
* `PastSliceActionContinuityStatementGen'` → PastSplittingActionGenSplit:150, open (J110);
* `PastSliceActionChartStatementGen'` → PastSplittingActionGenSplit:181, open;
* `CentredLimitWindowLinkTimeLipschitzStatementGen` →
  CentredLimitWindowFiberConstancyGenSplit:235, open (port);
* `CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen` →
  CentredLimitWindowFiberConstancyGenSplit:453, open (port);
* `CentredLimitWindowLinkStepCaptureStatementGen` →
  CentredLimitWindowFiberConstancyGenSplit:406, open (J109);
* `CentredLimitWindowFiberClosedStatementGen` → CentredLimitWindowFiberOriginGenSplit:218,
  open (port);
* `CentredLimitWindowLevelSurvivalStatementGen` → CentredLimitWindowFiberOriginGenSplit:313,
  open;
* `CentredPoleCylinderSupBoundStatementGen` → CentredPolePastLaplacianBoundGenSplit:77,
  open (J104);
* `PoleInteriorHessianEstimateStatement` → CentredPolePastLaplacianBoundGenSplit:110,
  open (J104).

No open leaf had an unassembled proof at HEAD: every leaf above has no theorem with that
conclusion, and no alternative closer of any node above it has all children proved. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **PW-S over its three open leaves** (the centre-exists and chart-recentre children
are proved). -/
theorem weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep
    (hWC : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E)
    (hDrift : WeakBckwdsDevWideSlabCentreDriftStatement.{u} E)
    (hLoc : WeakBckwdsDevWideSlabCentreLocateStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWideSlab_of_children
    (weakBckwdsDevNoExpansionWideSlabFlatCentre_of_children weakBckwdsDevWideSlabCentreExists
      (weakBckwdsDevWideSlabCentreFlat_of_worldlineChart hWC)
      (weakBckwdsDevWideSlabCentreW1_of_drift hDrift))
    (weakBckwdsDevWideSlabCapture_of_locate hLoc)

/-- **hDevWA over its open leaves after the sweep**: the kernel-jet and heat-jet leaves are
proved; the curvature, capture-potential, far-potential and mass-floor binders are pushed to
their committed children. -/
theorem weakBckwdsFlatDevelopmentWA_of_sweep
    (hWC : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E)
    (hDrift : WeakBckwdsDevWideSlabCentreDriftStatement.{u} E)
    (hLoc : WeakBckwdsDevWideSlabCentreLocateStatement.{u} E)
    (hPWP : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hCapRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E)
    (hFarConc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hLipScalar : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s))
    (hLipTrace : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s))
    (hLipBracket : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s))
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hKDTime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E)
    (hLapTime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  have hPWS := weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep hWC hDrift hLoc
  exact weakBckwdsFlatDevelopmentWA_of_remainingLeaves
    (weakBckwdsDevNoExpansionCurvPastRadius_of_slab hPWS)
    (weakBckwdsDevNoExpansionCurvPastPotential_of_widePotential hPWP)
    (weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children hSC
      (weakBckwdsDevNoExpansionCurvPastWide_of_slab_widePotential hPWS hPWP))
    (weakBckwdsDevNoExpansionCapturePotential_of_widePotential hPWP) hCapRow
    (weakBckwdsDevNoExpansionFarPotentialLower_of_concentration hFarConc) hFarCoord
    limitRowKernelJetChartBall limitRowHeatJetOnCompact hLipScalar hLipTrace hLipBracket
    (weakBckwdsDevRowSliceKernelMassFloor'_of_volume hVol) hKDTime hLapTime

/-- **The flat product component (decay child 5) over its open leaves**: fiber survival and
the leaves of the translation slice (α1′, α2a′ via the spacetime splitting, α2b, αL, α3a′ via
κ1/κ3/κ4, α3b′). -/
theorem centredLimitFlatComponentGen_of_sweep {n : ℕ}
    (hfib : CentredLimitFiberSurvivalStatementGen.{u} E n)
    (hcoord : CentredLimitWindowCoordinateStatementGen'.{u} E n)
    (htlim : CentredPastTiedLimitStatementGen'.{u} E n)
    (htlin : CentredPastTiedLinesStatementGen'.{u} E n)
    (hacore : PastSliceActionCoreStatementGen'.{u})
    (hacont : PastSliceActionContinuityStatementGen'.{u})
    (hachart : PastSliceActionChartStatementGen'.{u})
    (hpar : ParallelGradientTranslationStatementGen.{u})
    (horth : OrthonormalGradientLipschitzStatementGen.{u})
    (hlip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n)
    (hport : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n)
    (hstep : CentredLimitWindowLinkStepCaptureStatementGen.{u} E n)
    (hclosed : CentredLimitWindowFiberClosedStatementGen.{u} E n)
    (hlevel : CentredLimitWindowLevelSurvivalStatementGen.{u} E n)
    (hcpt : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CentredLimitFlatComponentStatementGen.{u} E n :=
  centredLimitFlatComponentGen_of_fiber_translationSlice hfib
    (centredLimitFlatTranslationSliceGen_of_children hcoord
      (centredLimitWindowGradientLinesGen'_of_splittingChildren htlim htlin
        (pastSplittingActionGen'_of_core_continuity_chart hacore hacont hachart))
      hpar horth
      (centredLimitWindowFiberOriginGen_of_children
        (centredLimitWindowFiberConstancyGen_of_openChildren hlip hport hstep) hclosed hlevel)
      hcpt)

end Generic

/-- **The open leaves of the general-`n` spine at dimension `n`** after the J111 sweep
(`E = ℝⁿ`): the hDevWA leaves of `weakBckwdsFlatDevelopmentWA_of_sweep` and the A leaves of
`centredPastFlatChartsGen_of_sweep`. A conjunction of committed frozen leaf Props; nothing
else. -/
structure SpineSweepLeavesAt (n : ℕ) : Prop where
  wc : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} (EuclideanSpace ℝ (Fin n))
  drift : WeakBckwdsDevWideSlabCentreDriftStatement.{u} (EuclideanSpace ℝ (Fin n))
  locate : WeakBckwdsDevWideSlabCentreLocateStatement.{u} (EuclideanSpace ℝ (Fin n))
  pwp : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u}
    (EuclideanSpace ℝ (Fin n))
  sliceChart : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u}
    (EuclideanSpace ℝ (Fin n))
  capRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} (EuclideanSpace ℝ (Fin n))
  farConc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u}
    (EuclideanSpace ℝ (Fin n))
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
  claim : CentredLimitCentreClaimStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  split : CentredLimitPastSplittingStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  cap : CentredLimitBallCaptureStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  fib : CentredLimitFiberSurvivalStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  coord : CentredLimitWindowCoordinateStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n
  tlim : CentredPastTiedLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n
  tlin : CentredPastTiedLinesStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n
  acore : PastSliceActionCoreStatementGen'.{u}
  acont : PastSliceActionContinuityStatementGen'.{u}
  achart : PastSliceActionChartStatementGen'.{u}
  par : ParallelGradientTranslationStatementGen.{u}
  orth : OrthonormalGradientLipschitzStatementGen.{u}
  lip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  port : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u}
    (EuclideanSpace ℝ (Fin n)) n
  step : CentredLimitWindowLinkStepCaptureStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  closed : CentredLimitWindowFiberClosedStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  level : CentredLimitWindowLevelSurvivalStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  cpt : CentredLimitWindowFiberCompactStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n
  sup : CentredPoleCylinderSupBoundStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
  hess : PoleInteriorHessianEstimateStatement.{u} (EuclideanSpace ℝ (Fin n))

namespace SpineSweepLeavesAt

variable {n : ℕ}

/-- hDevWA at `ℝⁿ` from the sweep leaves. -/
theorem devWA (h : SpineSweepLeavesAt.{u} n) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  weakBckwdsFlatDevelopmentWA_of_sweep h.wc h.drift h.locate h.pwp h.sliceChart h.capRow
    h.farConc h.farCoord h.lipScalar h.lipTrace h.lipBracket h.vol h.kdTime h.lapTime

/-- The past curvature decay (A child 1) at `ℝⁿ` from the sweep leaves; children (1) and (4)
are proved (`centredPoleForwardEntropyGen`, `centredLimitPastRicciFlatGen_of_claim`). -/
theorem decay (h : SpineSweepLeavesAt.{u} n) :
    CentredPastCurvatureDecayStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  centredPastCurvatureDecayGen_of_children centredPoleForwardEntropyGen h.claim h.split
    (centredLimitPastRicciFlatGen_of_claim h.claim)
    (centredLimitFlatComponentGen_of_sweep h.fib h.coord h.tlim h.tlin h.acore h.acont
      h.achart h.par h.orth h.lip h.port h.step h.closed h.level h.cpt)
    h.cap

/-- **A (`CentredPastFlatChartsStatementGen`) at `ℝⁿ` from the sweep leaves**: children (2),
(3), A2a-c proved; (4) from the decay (J75); (5) over the pole value, whose Laplacian decay
comes from A1 and whose Laplacian bound from its two J104 children. -/
theorem pastFlatCharts (h : SpineSweepLeavesAt.{u} n) :
    CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n := by
  have hA1 : CentredPastFlatLimitChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
    centredPastFlatLimitChartsGen_of_children
      (centredPastFlatDevelopingChartsGen_of_children h.decay (nearlyFlatExpChartsGen n)
        (pastWindowOfSliceGen n))
      (centredPastFlatChartsInjectiveGen_of_decay h.decay)
  exact centredPastFlatChartsGen_of_limitCharts hA1
    (centredPastLinearCoordinatesGen_of_children (centredPastSliceJetBoundsGen n)
      (centredPastSliceHessianDecayGen n) (centredPastSliceGramGen n)
      (centredPastPoleValueGen_of_children
        (centredPolePastLaplacianBoundGen_of_children h.sup h.hess)
        (centredPolePastLaplacianDecayGen_of_charts hA1)))

end SpineSweepLeavesAt

/-- **hLim-Gen at `ℝⁿ` over the sweep leaves** (spine leaf C proved by J61). -/
theorem hLimGen_of_sweep_at {n : ℕ} (h : SpineSweepLeavesAt.{u} n) :
    CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  hLimGen_of_spineLeaves_at h.pastFlatCharts (centredForwardCoordinatesGen n _) h.devWA

/-- **hLim-Gen for every `n ≥ 2` over the sweep leaves.** -/
theorem hLimGen_of_sweep (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{u} n) :
    ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  fun n hn => hLimGen_of_sweep_at (h n hn)

/-- **CSR`(n, 3)` in every dimension over the sweep leaves.** -/
theorem canonicalSplittingRegularityThree_of_sweep
    (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{u} n) :
    ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3 :=
  canonicalSplittingRegularityThree_of_spineLeaves (fun n hn => (h n hn).pastFlatCharts)
    (fun n _ => centredForwardCoordinatesGen n _) (fun n hn => (h n hn).devWA)

/-- **CSR`(n, 4)` in every dimension (`hcsr` of the 2.16/2.18/2.18(e) closers) over the sweep
leaves.** -/
theorem canonicalSplittingRegularityFour_of_sweep
    (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{0} n) :
    CanonicalSplittingRegularityFourStatement :=
  canonicalSplittingRegularityFour_of_spineLeaves (fun n hn => (h n hn).pastFlatCharts)
    (fun n _ => centredForwardCoordinatesGen n _) (fun n hn => (h n hn).devWA)

/-- **Box #2, Bamler III Addendum 2.7**, over the sweep leaves. -/
theorem bamStruct_add_2_7_of_sweep (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_spineLeaves (fun n hn => (h n hn).pastFlatCharts)
    (fun n _ => centredForwardCoordinatesGen n _) (fun n hn => (h n hn).devWA)

/-- **Box #3, Bamler III Theorem 2.10**, over the sweep leaves. -/
theorem bamStruct_thm_2_10_of_sweep (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_spineLeaves (fun n hn => (h n hn).pastFlatCharts)
    (fun n _ => centredForwardCoordinatesGen n _) (fun n hn => (h n hn).devWA)

/-- **Box #4, Bamler III Theorem 2.11**, over the sweep leaves. -/
theorem bamStruct_thm_2_11_of_sweep (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_spineLeaves (fun n hn => (h n hn).pastFlatCharts)
    (fun n _ => centredForwardCoordinatesGen n _) (fun n hn => (h n hn).devWA)

/-- **Box #6, Bamler III Theorem 2.5 (`ℛ ⊆ ℛ*`)**, over the sweep leaves. -/
theorem bamStruct_thm_2_5_of_sweep (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_spineLeaves (fun n hn => (h n hn).pastFlatCharts)
    (fun n _ => centredForwardCoordinatesGen n _) (fun n hn => (h n hn).devWA)

/-- **Box #8, Bamler III Theorem 2.4(b)**, over the sweep leaves. -/
theorem bamStruct_thm_2_4b_of_sweep (h : ∀ n : ℕ, 2 ≤ n → SpineSweepLeavesAt.{0} n) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_spineLeaves (fun n hn => (h n hn).pastFlatCharts)
    (fun n _ => centredForwardCoordinatesGen n _) (fun n hn => (h n hn).devWA)

end RicciFlow.Bamler.Structure
