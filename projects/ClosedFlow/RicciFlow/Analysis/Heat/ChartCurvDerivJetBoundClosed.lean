/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBoundProof
import RicciFlow.Analysis.Heat.ChartRm04JetFormulaProof
import RicciFlow.Analysis.Heat.TowerJetBoundProof

/-!
# The chart curvature-derivative jet bound, closed

`ChartCurvDerivJetBoundStatement` with both children proved: the `Rm^{0,4}` jet formula
`chartRm04JetFormula` and the coordinate tower bound `towerJetBound`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Analysis.Heat.HamiltonChart

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The chart curvature-derivative jet bound**, with no hypotheses. -/
theorem chartCurvDerivJetBound : ChartCurvDerivJetBoundStatement.{u} E :=
  chartCurvDerivJetBound_of_children (E := E) (chartRm04JetFormula (E := E)) towerJetBound

end RicciFlow.Analysis.Heat.HamiltonChart
