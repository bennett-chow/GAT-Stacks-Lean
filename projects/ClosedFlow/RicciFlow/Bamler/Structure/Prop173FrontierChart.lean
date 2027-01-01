/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierFour
import RicciFlow.Bamler.Structure.SliceChartAssembly

/-! # Proposition 17.3 with the selected-fiber slice charts discharged

Bamler III, arXiv:2009.03243v2, `Prop_eps_reg_codim_4_weaker` (TeX line 6003). Chat B's
`selectedFiberSliceChart` (order-3 Lemma 9.15(b), `SliceChartAssembly.lean`) proves
`SelectedFiberSliceChartStatement`, so it drops out of the two frontier compositions
of `Prop173FrontierFour.lean`. Composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition 17.3, frontier without the slice-chart input.** -/
theorem prop173_frontier_chart
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_four selectedFiberSliceChart hCodim2 hLim hCharts

/-- **Proposition 17.3 in dimension four, without the slice-chart input.** -/
theorem prop173_frontier_codimTwoGen_chart (hdim : Module.finrank ℝ E = 4)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_codimTwoGen hdim selectedFiberSliceChart hFlatG hConeLimG hDegG hLim hCharts

end RicciFlow.Bamler.Structure
