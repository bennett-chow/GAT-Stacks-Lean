/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConstruct
import RicciFlow.Bamler.Structure.LimitRowGlueCenterPerChart
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionClosed

/-! # The centre-of-mass construction over its three open children

Bamler II, arXiv v2, Theorem 9.31. Of the five children of `limitRowGlueCenter_of_children`, the
transitions (`limitRowGlueTransition`) and the per-chart weights (`limitRowGlueCenterPerChart`)
are proved. `limitRowGlueCenter_of_open` proves `LimitRowGlueCenterStatement E` over the
remaining three: the chart Gram symmetry and positivity, the chart consistency of the centres,
and the structure fields.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The centre-of-mass construction over its three open children.** -/
theorem limitRowGlueCenter_of_open (hgram : LimitRowGlueChartGramSymmPosStatement.{u})
    (hcons : LimitRowGlueCenterChartConsistencyStatement.{u} E)
    (hfields : LimitRowGlueCenterFieldsStatement.{u} E) :
    LimitRowGlueCenterStatement.{u} E :=
  limitRowGlueCenter_of_children limitRowGlueTransition hgram hcons limitRowGlueCenterPerChart
    hfields

end RicciFlow.Bamler.Structure
