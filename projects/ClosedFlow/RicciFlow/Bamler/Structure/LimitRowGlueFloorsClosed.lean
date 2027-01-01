/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsProved
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsWorldline
import RicciFlow.Bamler.Structure.LimitRowGlueWorldlineChartField

/-! # The floors of the glued maps, unconditionally

Bamler II, arXiv v2, Theorem 9.31 (journal Theorem 9.21). The worldline child is closed by
`limitRowGlueFloorsWorldline_of_chart` over the proved chart statement
`limitRowGlueFloorsWorldlineChart`, so both floors of `LimitRowGlueFloorsProved` hold.

* `limitRowGlueFloorsWorldline`: `LimitRowGlueFloorsWorldlineStatement E`.
* `limitRowGlueRadiusFloorClosed`: `LimitRowGlueRadiusFloorStatement E`.
* `limitRowGlueDensityFloorClosed`: `LimitRowGlueDensityFloorStatement E`.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Worldlines of the glued maps** (Theorem 9.31), unconditionally. -/
theorem limitRowGlueFloorsWorldline : LimitRowGlueFloorsWorldlineStatement.{u} E :=
  limitRowGlueFloorsWorldline_of_chart limitRowGlueFloorsWorldlineChart

/-- **The radius floor of the glued maps**, unconditionally. -/
theorem limitRowGlueRadiusFloorClosed : LimitRowGlueRadiusFloorStatement.{u} E :=
  limitRowGlueRadiusFloor limitRowGlueFloorsWorldline

/-- **The kernel floor of the glued maps**, unconditionally. -/
theorem limitRowGlueDensityFloorClosed : LimitRowGlueDensityFloorStatement.{u} E :=
  limitRowGlueDensityFloor limitRowGlueFloorsWorldline

end RicciFlow.Bamler.Structure
