/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistencySliceBounds
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistencyActivePoints
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistencyChartChange

/-!
# Centre chart consistency, closed

`LimitRowGlueCenterChartConsistencyStatement E` holds outright: it is
`limitRowGlueCenterChartConsistency_of_children` applied to the three proved children
`lrgccSliceBounds`, `lrgccActivePoints` and `lrgccChartChange`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Centre chart consistency** (`Θ^α = Θ^β` on matched pairs), with no hypotheses. -/
theorem limitRowGlueCenterChartConsistency :
    LimitRowGlueCenterChartConsistencyStatement.{u} E :=
  limitRowGlueCenterChartConsistency_of_children lrgccSliceBounds lrgccActivePoints
    lrgccChartChange

end RicciFlow.Bamler.Structure
