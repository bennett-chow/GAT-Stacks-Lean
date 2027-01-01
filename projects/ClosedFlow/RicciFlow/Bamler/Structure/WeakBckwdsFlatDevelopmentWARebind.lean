/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAOpenLeaves
import RicciFlow.Bamler.Structure.LaneAClosuresNov30
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchJacobianProof
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchGradientLowerProof
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchGradientJacobianProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallPseudo
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCaptureProofFloor
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarRowProof
import RicciFlow.Bamler.Structure.LimitRowBackwardBallChartCaptureProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevCoordPStarRadiusProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityScalarL1
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityBracketL1
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityTraceL1
import RicciFlow.Bamler.Structure.LimitRowKernelJetOnCompactProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceChartCaptureProof

/-! # `hDevWA` rebound over its remaining open leaves

Bamler III, arXiv:2009.03243v2, `Lem_weak_bckwds_pseudo` and Theorem 15.60. Assembly only, no
new mathematics.

* `thm1560RowTransplantPinchGradient`: (P3) with no hypotheses, from the proved (P2), (P3a) and
  (P3b) through `thm1560RowTransplantPinchGradient_of_children`.
* `thm1560KernelIdentity`: the Theorem 15.60 kernel identity (`hK`) with no hypotheses, through
  `thm1560KernelIdentity_of_pinchChildren`.
* `weakBckwdsFlatDevelopmentWA_of_remainingLeaves`: `WeakBckwdsFlatDevelopmentWAStatement` with
  each of the eight binders of `weakBckwdsFlatDevelopmentWA_of_openLeaves` followed down its
  committed closers and every proved node plugged in:
  - Curv over CurvPast (Radius, Potential) and CurvBall (InitialGeometry);
  - Capture through `weakBckwdsDevNoExpansionCapture_of_curv`, sharing Curv, over the capture
    potential and the singular-row children;
  - FarLimit over FarRow, over the far potential lower bound and the far coordinate bound;
  - `hK` proved;
  - LocalSeqTime' and LocalSeqSpace' over LocalC1', LocalJetBound', the proved backward-ball
    capture, the kernel jet on compacta (over its coordinate-ball child) and the coordinate jet
    (proved `P*'` radius, heat jet);
  - KernelDefect' over the slice leaves (local Lipschitz bounds for the three defects and the
    kernel mass floor; the three window `L¹` bounds are proved) and the time shift;
  - SplitLapPairing' over the proved slice time derivative and the Laplacian time shift. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.60, (P3), proved**: the gradient pinch of the row transplants, from the proved
(P2) `thm1560RowTransplantPinchJacobian`, (P3a) `thm1560RowTransplantPinchGradientLower` and
(P3b) `thm1560RowTransplantPinchGradientJacobian`. -/
theorem thm1560RowTransplantPinchGradient :
    Thm1560RowTransplantPinchGradientStatement.{u} E :=
  thm1560RowTransplantPinchGradient_of_children thm1560RowTransplantPinchJacobian
    thm1560RowTransplantPinchGradientLower thm1560RowTransplantPinchGradientJacobian

/-- **Theorem 15.60 (2), the kernel identity, proved** (the binder `hK` of the flat
development), from the proved (P2) and (P3). -/
theorem thm1560KernelIdentity : Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_pinchChildren thm1560RowTransplantPinchJacobian
    thm1560RowTransplantPinchGradient

/-- **`hDevWA` over its remaining open leaves.** `WeakBckwdsFlatDevelopmentWAStatement` from the
fifteen leaves of `weakBckwdsFlatDevelopmentWA_of_openLeaves` that are still open; every proved
node below its eight binders is plugged in (see the module docstring). -/
theorem weakBckwdsFlatDevelopmentWA_of_remainingLeaves
    (hCurvPastRad : WeakBckwdsDevNoExpansionCurvPastRadiusStatement.{u} E)
    (hCurvPastPot : WeakBckwdsDevNoExpansionCurvPastPotentialStatement.{u} E)
    (hCurvBallIG : WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement.{u} E)
    (hCapPot : WeakBckwdsDevNoExpansionCapturePotentialStatement.{u} E)
    (hCapRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E)
    (hFarPot : WeakBckwdsDevNoExpansionFarPotentialLowerStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hKerBall : LimitRowKernelJetChartBallStatement.{u} E)
    (hHeatJet : LimitRowHeatJetOnCompactStatement.{u} E)
    (hLipScalar : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s))
    (hLipTrace : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s))
    (hLipBracket : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s))
    (hMass : WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E)
    (hKDTime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E)
    (hLapTime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  have ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E :=
    weakBckwdsDevNoExpansionCurv_of_children
      (weakBckwdsDevNoExpansionCurvPast_of_children hCurvPastRad hCurvPastPot)
      (weakBckwdsDevNoExpansionCurvBall_of_initialGeometry hCurvBallIG)
  have hC1 : WeakBckwdsDevRowRadialLocalC1Statement'.{u} E :=
    weakBckwdsDevRowRadialLocalC1'_of_jet
      (weakBckwdsDevRowRadialLocalJetBound'_of_children limitRowBackwardBallChartCapture
        (limitRowKernelJetOnCompact_of_children hKerBall)
        (weakBckwdsDevRowCoordJetOnCompact'_of_children weakBckwdsDevCoordPStarRadius hHeatJet))
  have hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E :=
    weakBckwdsDevRowRadialKernelDefectSmallAtRegular'_of_sliceTime
      (weakBckwdsDevRowRadialKernelDefectSmallAtSlice'_of_leaves
        (weakBckwdsDevRowSliceScalarSmall'_of_local hLipScalar hMass
          weakBckwdsDevRowSliceScalarWindowL1Small')
        (weakBckwdsDevRowSliceTraceSmall'_of_local hLipTrace hMass
          weakBckwdsDevRowSliceTraceWindowL1Small')
        (weakBckwdsDevRowSliceBracketSmall'_of_local hLipBracket hMass
          weakBckwdsDevRowSliceBracketWindowL1Small'))
      hKDTime
  exact weakBckwdsFlatDevelopmentWA_of_openLeaves ha
    (weakBckwdsDevNoExpansionCapture_of_curv ha hCapPot hCapRow)
    (weakBckwdsDevNoExpansionFarLimit_of_row
      (weakBckwdsDevNoExpansionFarRow_of_children hFarPot hFarCoord))
    thm1560KernelIdentity
    (weakBckwdsDevRowRadialLocalSeqTime'_of_C1 hC1)
    (weakBckwdsDevRowRadialLocalSeqSpace'_of_C1 hC1)
    hKD
    (weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_sliceTime
      weakBckwdsDevRowSplitTimeDerivSmallAtSlice' hLapTime)

end RicciFlow.Bamler.Structure
