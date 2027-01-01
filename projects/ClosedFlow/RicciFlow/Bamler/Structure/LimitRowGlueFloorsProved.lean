/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsTimeShift
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosedOverChildren

/-! # The two floors of the glued maps over the worldline child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21). The slice capture child is proved
(`limitRowGlueFloorsSliceCapture`); the time-shift child is reduced to the worldline child
`LimitRowGlueFloorsWorldlineStatement E` (`limitRowGlueFloorsTimeShift_of_worldline`).

* `limitRowGlueRadiusFloor`: `LimitRowGlueRadiusFloorStatement E` over the worldline child.
* `limitRowGlueDensityFloor`: `LimitRowGlueDensityFloorStatement E` over the worldline child.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The radius floor of the glued maps over the worldline child.** -/
theorem limitRowGlueRadiusFloor (hW : LimitRowGlueFloorsWorldlineStatement.{u} E) :
    LimitRowGlueRadiusFloorStatement.{u} E :=
  limitRowGlueRadiusFloor_of_sliceShift limitRowGlueFloorsSliceCapture
    (limitRowGlueFloorsTimeShift_of_worldline hW)

/-- **The kernel floor of the glued maps over the worldline child.** -/
theorem limitRowGlueDensityFloor (hW : LimitRowGlueFloorsWorldlineStatement.{u} E) :
    LimitRowGlueDensityFloorStatement.{u} E :=
  limitRowGlueDensityFloor_of_sliceShift limitRowGlueFloorsSliceCapture
    (limitRowGlueFloorsTimeShift_of_worldline hW)

end RicciFlow.Bamler.Structure
