/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusCapture

/-! # The per-chart curvature-radius floor, closed

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), in atlas form.

`limitRowLocalChartsRadiusFloor` proves `LimitRowLocalChartsRadiusFloorStatement E`
(`LimitRowLocalCharts.lean`) from the assembly `limitRowLocalChartsRadiusFloor_of_children`
and its two children, `limitRowLocalChartsRadiusCapture` and
`limitRowLocalChartsRadiusCurvature`.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The per-chart curvature-radius floor** (Bamler II Theorem 9.21(a); see the module
docstring). -/
theorem limitRowLocalChartsRadiusFloor : LimitRowLocalChartsRadiusFloorStatement.{u} E :=
  limitRowLocalChartsRadiusFloor_of_children limitRowLocalChartsRadiusCapture
    limitRowLocalChartsRadiusCurvature

end RicciFlow.Bamler.Structure
