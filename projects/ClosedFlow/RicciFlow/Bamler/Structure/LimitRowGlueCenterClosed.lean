/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterWired
import RicciFlow.Bamler.Structure.LimitRowGlueChartGramSymmPos
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistencyClosed
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsPieces
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsReparam
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsSlice
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsInj
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsEquicontProof
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsSmooth

/-!
# The centre-of-mass construction, closed

`LimitRowGlueCenterFieldsStatement E` and `LimitRowGlueCenterStatement E` hold outright.
The fields close over their six proved children (pieces, reparametrization, slice,
injectivity, equicontinuity, smoothness); the construction is `limitRowGlueCenter_of_open`
over Lane C's `limitRowGlueChartGramSymmPos`, `limitRowGlueCenterChartConsistency` and the
fields.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The centre fields**, with no hypotheses. -/
theorem limitRowGlueCenterFields : LimitRowGlueCenterFieldsStatement.{u} E :=
  limitRowGlueCenterFields_of_children limitRowGlueCenterFieldsPieces
    limitRowGlueCenterFieldsReparam limitRowGlueCenterFieldsSlice limitRowGlueCenterFieldsInj
    limitRowGlueCenterFieldsEquicont limitRowGlueCenterFieldsSmooth

/-- **The centre-of-mass construction** (via G1 + G2), with no hypotheses. -/
theorem limitRowGlueCenter : LimitRowGlueCenterStatement.{u} E :=
  limitRowGlueCenter_of_open limitRowGlueChartGramSymmPos limitRowGlueCenterChartConsistency
    limitRowGlueCenterFields

end RicciFlow.Bamler.Structure
