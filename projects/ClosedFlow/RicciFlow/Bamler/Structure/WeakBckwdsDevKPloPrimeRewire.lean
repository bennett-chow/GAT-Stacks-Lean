/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCapturePrimeConsumer
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseMomentLowerProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitChartRegularProof
import RicciFlow.Bamler.Structure.LimitRowBackwardBallVolumeFloorSplit
import RicciFlow.Bamler.Structure.LimitRowScalarChartGramC3BoundProof
import RicciFlow.Bamler.Structure.LimitRowLaplacianFormulaC1Proof

/-! # hDevWA rewired onto the off-axis leaf (KP-lo′) (job J553)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7183–7298; the off-axis bound `|y∞(z'∞)|² ≤ C` of `eq_bounds_limit_mu` (about line 7258).

**Where (KP-lo) enters.** In `weakBckwdsFlatDevelopmentWA_of_frontier_of_capture'` (and so in
`weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture'`) the leaf (KP-lo)
`WeakBckwdsDevStaticConeBaseMomentLowerStatement` is used once: in
`weakBckwdsDevStaticConeFarKernelPersist_of_children hKPlo hKPup`, i.e. (KP), which with (FC)
`weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ` gives (FX) through
`weakBckwdsDevStaticConeFarKernel_of_children`. (FX) then feeds the worldline point, centre
curvature and far flat ball nodes of the closer.

**The rewire.** J546 proved (KP) over (KP-lo′), (KP-up) and (FC)
(`weakBckwdsDevStaticConeFarKernelPersist_of_children'`). Here (FC) is the same proved reduction
`weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ` already used for (FX), so the closers below
are the old ones with `hKPlo` replaced by `hKPlo′` and no other new hypothesis:
`weakBckwdsFlatDevelopmentWA_of_frontier_of_capture''` and
`weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''`.

**Proved hypotheses discharged.** `weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq`
also removes the binders that are now theorems: `hreg` (J544,
`weakBckwdsDevSlabLimitChartRegular`), `hVol` (`limitRowBackwardBallVolumeFloor`), `hRball`
(`limitRowScalarJetChartBall`), `hGrad` and `hPot` (from (J)), and puts `hLap` on (Δ-id-pt)
`LimitRowLaplacianReadEqFormulaStatement` through J538's
`weakBckwdsDevRowLocalJetBoundC3'_of_readEq`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **hDevWA over the leaves of `weakBckwdsFlatDevelopmentWA_of_frontier_of_capture'` with
(KP-lo′) in place of (KP-lo).** The same glue; (KP) is
`weakBckwdsDevStaticConeFarKernelPersist_of_children'` over (KP-lo′), (KP-up) and the (FC) that
`hFCQ` already gives. -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier_of_capture''
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let fc := weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ
  let sc := weakBckwdsDevStaticConeFarFlat_of_survival hB2 hreg hsv
    (weakBckwdsDevSlabFarLimitFlatSlice_of_children hb1 hb2) hB3c
  let fx := weakBckwdsDevStaticConeFarKernel_of_children
    (weakBckwdsDevStaticConeFarKernelPersist_of_children' hKPlo' hKPup fc) fc
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hRs hRt, hLap, hGrad, hPot⟩
  weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'
    (weakBckwdsDevWideSlabWorldlineChart_of_children
      (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx)
      (weakBckwdsDevWideSlabFarChart_of_staticCone sc))
    (weakBckwdsDevWideSlabCentreDrift_of_children
      (weakBckwdsDevWideSlabCentreCurv_of_staticCone sc fx) weakBckwdsDevWideSlabRowDrift)
    hSC
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
      (weakBckwdsDevFarKernelMassBall_of_children
        (weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx) weakBckwdsDevFarPStarContainment))
    hFarCoord lip.1 lip.2.1 lip.2.2 hVol weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
    weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'

/-- **hDevWA over the sixteen leaves of `weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture'`
with (KP-lo′) in place of (KP-lo)**: (R-space) and (R-time) through the coordinate-ball child. -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hRball : LimitRowScalarJetChartBallStatement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_frontier_of_capture'' hB2 hreg hsv hb1 hb2 hB3c hKPlo' hKPup
    hFCQ hSC hFarCoord hVol (limitRowScalarJetOnCompact_of_chartBall hRball).1
    (limitRowScalarJetOnCompact_of_chartBall hRball).2 hLap hGrad hPot

/-- **hDevWA over (KP-lo′) with the proved leaves discharged.** As
`weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''` with `hreg`
(`weakBckwdsDevSlabLimitChartRegular`), `hVol` (`limitRowBackwardBallVolumeFloor`) and `hRball`
(`limitRowScalarJetChartBall`) supplied, and the three kernel atom jets taken from (J)
`weakBckwdsDevRowLocalJetBoundC3'_of_readEq` over (Δ-id-pt). Eleven open binders. -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hpt : LimitRowLaplacianReadEqFormulaStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let hJ := weakBckwdsDevRowLocalJetBoundC3'_of_readEq hpt
  weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture'' hB2 weakBckwdsDevSlabLimitChartRegular
    hsv hb1 hb2 hB3c hKPlo' hKPup hFCQ hSC hFarCoord limitRowBackwardBallVolumeFloor
    limitRowScalarJetChartBall hJ.2.1 hJ.2.2.1 hJ.2.2.2

end RicciFlow.Bamler.Structure
