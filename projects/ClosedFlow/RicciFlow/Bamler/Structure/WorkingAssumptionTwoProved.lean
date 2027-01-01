/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop161Proved
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo

/-! # The working assumption at `Δ = 2`, proved (Cor 16.2, line 5873)

`WorkingAssumptionStatement E 2` from the hypothesis-free Prop 16.1 (`epsRegCodimTwoDomain`). -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cor 16.2: the working assumption at `Δ = 2`, proved** (every dimension). -/
theorem workingAssumptionTwo : WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children epsRegCodimTwoDomain

end RicciFlow.Bamler.Structure
