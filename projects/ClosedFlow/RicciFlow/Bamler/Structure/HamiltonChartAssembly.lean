/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvTower
import RicciFlow.Analysis.Heat.TowerRicciGrowth
import RicciFlow.Analysis.Heat.HamiltonChartChildren
import RicciFlow.Bamler.Structure.ChartCoresAssembly

/-! # Hamilton's coordinate lemma, assembled

With the tower identity (`chartCurvTower`) and the Euclidean growth estimate
(`towerRicciGrowth`) proved, the coordinate Ricci growth estimate, Hamilton's spatial
statement, and the Shi-type chart metric bound are unconditional. Consequently Theorem 15.50
(slice form, Bamler III TeX l.5331) is proved, and the §16 almost-cone slice is open only in
the slice equicontinuity child. Composition only.
-/

set_option autoImplicit false
universe u uE

namespace RicciFlow.Bamler.Structure

open RicciFlow.Analysis.Heat.ChartRicciGrowth RicciFlow.Analysis.Heat.TowerRicciGrowth
  RicciFlow.Analysis.Heat.HamiltonChart RicciFlow.Analysis.Heat.ChartCurvature

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Hamilton's coordinate Ricci growth estimate, proved.** -/
theorem chartRicciDerivativeGrowth : ChartRicciDerivativeGrowthStatement.{u} E :=
  chartRicciDerivativeGrowth_of_tower (E := E) (chartCurvTower E) towerRicciGrowth

variable (E) in
/-- **Hamilton's spatial chart statement, proved.** -/
theorem hamiltonChartSpatial : HamiltonChartSpatialStatement.{u} E :=
  hamiltonChartSpatial_of_growth E (chartRicciDerivativeGrowth E)

variable (E) in
/-- **The Shi-type chart metric bound, proved.** -/
theorem ricciFlowChartMetricFamilyBound : RicciFlowChartMetricFamilyBoundStatement.{u} E :=
  ricciFlowChartMetricFamilyBound_of_hamilton E (hamiltonChartSpatial E)
    coordinateFlowJointBound

/-- **Theorem 15.50 (slice form, `Thm_limit_from_strong_splitting`), proved.** -/
theorem limitFromStrongSplitting [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h2 : 2 ≤ Module.finrank ℝ E) : LimitFromStrongSplittingStatement.{u} E k :=
  limitFromStrongSplitting_hamilton h2 (hamiltonChartSpatial E) coordinateFlowJointBound

/-- **The almost-cone slice, open only in the slice equicontinuity child.** -/
theorem codimTwoAlmostConeSlice_of_equicontinuity {n : ℕ}
    (hC : AlmostConeSliceDefectSliceEquicontinuityStatement.{u} E (codimTwoSplitDim n)) :
    CodimTwoAlmostConeSliceStatement.{u} E n :=
  codimTwoAlmostConeSlice_of_hamilton (hamiltonChartSpatial E) coordinateFlowJointBound hC

end RicciFlow.Bamler.Structure
