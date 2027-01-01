/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationPairContinuityProof

/-! # The time-translation defect, closed

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, TeX lines 5487–5496. With the three
generic children of the integrated translation derivative proved
(`heatTranslationPairHasDeriv`, `heatTranslationPairStartContinuity`,
`heatTranslationPairDerivContinuity`), the frozen children `HeatTranslationDerivativeStatement`
and `RicciFlowHeatTranslationDefectStatement` hold without hypotheses.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`HeatTranslationDerivativeStatement`, closed.** -/
theorem ricciFlowHeatTranslationDerivative_closed : HeatTranslationDerivativeStatement.{u} E :=
  heatTranslationDerivative_of_children heatTranslationPairHasDeriv
    heatTranslationPairStartContinuity heatTranslationPairDerivContinuity

/-- **`RicciFlowHeatTranslationDefectStatement`, closed.** -/
theorem ricciFlowHeatTranslationDefect_closed :
    RicciFlowHeatTranslationDefectStatement.{u} E :=
  ricciFlowHeatTranslationDefect_of_translationChildren heatTranslationPairHasDeriv
    heatTranslationPairStartContinuity heatTranslationPairDerivContinuity

end RicciFlow.Bamler.Structure
