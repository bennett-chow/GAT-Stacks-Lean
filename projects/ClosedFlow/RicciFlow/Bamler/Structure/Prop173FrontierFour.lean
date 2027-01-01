/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FactorTenScaling
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric

/-! # Proposition 17.3 at the current frontier

Bamler III, arXiv:2009.03243v2, `Prop_eps_reg_codim_4_weaker` (TeX line 6003). The
factor-ten scale reduction is proved (`factorTenEntropyScaleScaling`), and
`Prop_eps_reg_codim_2` is supplied by the model-generic Proposition 16.1 frontier.
The remaining inputs are Chat B's slice charts, Chat C's centred entropy limit, the
cone-link charts, and the three geometric §16 children. Composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition 17.3, frontier with the factor-ten scaling discharged.** -/
theorem prop173_frontier_four
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_centred hChart factorTenEntropyScaleScaling hCodim2 hLim hCharts

/-- **Proposition 17.3 in dimension four, with `Prop_eps_reg_codim_2` from the
generic §16 children.** -/
theorem prop173_frontier_codimTwoGen (hdim : Module.finrank ℝ E = 4)
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_four hChart (epsRegCodimTwoDomain_frontierGen hdim hFlatG hConeLimG hDegG)
    hLim hCharts

end RicciFlow.Bamler.Structure
