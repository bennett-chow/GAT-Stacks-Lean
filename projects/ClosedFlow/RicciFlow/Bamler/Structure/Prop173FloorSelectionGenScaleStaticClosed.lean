/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPrefixDrop
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenScalarStopping

/-! # Staticity at a passing radius for `k = n - 2` coordinates, closed

Bamler III, arXiv:2009.03243v2, `Cl_rprime_A_b`. Both children of
`splitPassingScaleStaticGen_of_children` are proved:
`splitScaleStaticCostWindowGen_holds` (`Prop173FloorSelectionGenPrefixDrop`) and
`splitScaleStaticScalarStoppingGen` (`Prop173FloorSelectionGenScalarStopping`).
-/

namespace RicciFlow.Bamler.Structure

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Staticity at a passing radius, `k = n - 2` coordinates, unconditional.** -/
theorem splitPassingScaleStaticGen (n : ℕ) : SplitPassingScaleStaticStatementGen.{u} E n :=
  splitPassingScaleStaticGen_of_children splitScaleStaticCostWindowGen_holds
    (splitScaleStaticScalarStoppingGen n)

end RicciFlow.Bamler.Structure
