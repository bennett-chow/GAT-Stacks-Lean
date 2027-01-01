/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsCurvature
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsCapture
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsDensity

/-! # The two floors of the glued maps over the remaining children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21). The curvature child is proved
(`limitRowGlueFloorsCurvature`); the capture child is reduced to the slice and time-shift
children (`limitRowGlueFloorsCapture_of_children`); the density child is reduced to pointwise
positivity of `v^∞` on `ℛ*`, proved (`limitRowStarDensityFloor`).

* `limitRowGlueRadiusFloor_of_sliceShift`: `LimitRowGlueRadiusFloorStatement E` over
  `LimitRowGlueFloorsSliceCaptureStatement E` and `LimitRowGlueFloorsTimeShiftStatement E`.
* `limitRowGlueDensityFloor_of_sliceShift`: `LimitRowGlueDensityFloorStatement E` over the
  same two children.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The radius floor of the glued maps over the slice and time-shift children.** -/
theorem limitRowGlueRadiusFloor_of_sliceShift
    (hslice : LimitRowGlueFloorsSliceCaptureStatement.{u} E)
    (hshift : LimitRowGlueFloorsTimeShiftStatement.{u} E) :
    LimitRowGlueRadiusFloorStatement.{u} E :=
  limitRowGlueRadiusFloor_of_children (limitRowGlueFloorsCapture_of_children hslice hshift)
    limitRowGlueFloorsCurvature

/-- **The kernel floor of the glued maps over the slice and time-shift children.** -/
theorem limitRowGlueDensityFloor_of_sliceShift
    (hslice : LimitRowGlueFloorsSliceCaptureStatement.{u} E)
    (hshift : LimitRowGlueFloorsTimeShiftStatement.{u} E) :
    LimitRowGlueDensityFloorStatement.{u} E :=
  limitRowGlueDensityFloor_of_children (limitRowGlueFloorsCapture_of_children hslice hshift)
    limitRowStarDensityFloor

end RicciFlow.Bamler.Structure
