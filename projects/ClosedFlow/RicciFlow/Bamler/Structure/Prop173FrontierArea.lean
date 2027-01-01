/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173AreaAssembly
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaUnconditional

/-! # Proposition 17.3 frontier with the attained area discharged

Bamler III, arXiv:2009.03243v2, `Prop_eps_reg_codim_4_weaker`. The kernel-mass-to-area
input of `prop173_frontier` is Chat B's unconditional `closedRowAttainedAreaOfKernelMass`.
This is a conditional theorem: Proposition 17.3 is not proved until the four remaining
inputs (slice charts, `Lem_improve_rrm_10`, cone-limit charts, floor chords) are.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Proposition 17.3 at the current frontier, area discharged.** -/
theorem prop173_frontier_area
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hImp : FactorTenImprovementStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E)
    (hChords : TwoSplitConeFloorChordsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier closedRowAttainedAreaOfKernelMass hChart hImp hCharts hChords

end RicciFlow.Bamler.Structure
