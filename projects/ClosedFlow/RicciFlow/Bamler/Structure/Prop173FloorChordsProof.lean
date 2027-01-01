/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeAnnulusCharts
import RicciFlow.Bamler.Structure.Prop173BufferedLowerLipschitz
import RicciFlow.Bamler.Structure.Prop173FrontierArea

/-! # The floor-chords child, proved; Proposition 17.3 over three inputs

Bamler III, arXiv:2009.03243v2, proof of `Prop_eps_reg_codim_4_weaker` (~7300–7346).
`TwoSplitConeFloorChordsStatement` follows from the proved annulus charts and the proved
buffered lower Lipschitz bound. Proposition 17.3 then rests on the slice charts,
`Lem_improve_rrm_10` (`FactorTenImprovementStatement`) and the cone-limit charts.
It is still a conditional theorem.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Floor chords** (`TwoSplitConeFloorChordsStatement`), proved. -/
theorem twoSplitConeFloorChords : TwoSplitConeFloorChordsStatement.{u} E :=
  twoSplitConeFloorChords_of_charts_bufferedLower twoSplitConeAnnulusCharts
    euclideanBufferedLowerLipschitz

/-- **Proposition 17.3 at the current frontier**: slice charts, `Lem_improve_rrm_10`
and the cone-limit charts. -/
theorem prop173_frontier_three
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hImp : FactorTenImprovementStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_area hChart hImp hCharts twoSplitConeFloorChords

end RicciFlow.Bamler.Structure
