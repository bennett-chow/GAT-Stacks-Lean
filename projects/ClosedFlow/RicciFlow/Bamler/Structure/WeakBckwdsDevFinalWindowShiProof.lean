/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiBall
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabFinalWindowFill

/-! # Child 4b assembled over the slice capture 4b-P1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294.

* `weakBckwdsDevFinalWindowShi_of_sliceCapture`: child 4b
  (`WeakBckwdsDevFinalWindowShiStatement`) over the one open child 4b-P1
  (`WeakBckwdsDevFinalWindowSliceCaptureStatement`, `WeakBckwdsDevFinalWindowShiBall.lean`).
  Child 4b-S (`closedRowShiTimeLipschitz`) and child 4b-P2 (`closedRowBallForward`) are proved.
* `weakBckwdsDevForwardSlabFinalWindow_of_initialGeometry_sliceCapture`: child 4
  (`WeakBckwdsDevForwardSlabFinalWindowStatement`) over 4a-IG and 4b-P1, through Lane B's
  `weakBckwdsDevForwardSlabFinalWindow_of_shi_initialGeometry`.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 4b over the slice capture 4b-P1.** -/
theorem weakBckwdsDevFinalWindowShi_of_sliceCapture
    (hP1 : WeakBckwdsDevFinalWindowSliceCaptureStatement.{u} E) :
    WeakBckwdsDevFinalWindowShiStatement.{u} E :=
  weakBckwdsDevFinalWindowShi_of_children
    (weakBckwdsDevFinalWindowParabolicBall_of_sliceCapture hP1) closedRowShiTimeLipschitz

/-- **Child 4 over 4a-IG and the slice capture 4b-P1.** -/
theorem weakBckwdsDevForwardSlabFinalWindow_of_initialGeometry_sliceCapture
    (hIG : WeakBckwdsDevFinalWindowInitialGeometryStatement.{u} E)
    (hP1 : WeakBckwdsDevFinalWindowSliceCaptureStatement.{u} E) :
    WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E :=
  weakBckwdsDevForwardSlabFinalWindow_of_shi_initialGeometry hIG
    (weakBckwdsDevFinalWindowShi_of_sliceCapture hP1)

end RicciFlow.Bamler.Structure
