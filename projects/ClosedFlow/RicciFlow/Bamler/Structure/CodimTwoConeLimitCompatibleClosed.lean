/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeLimitCompatibleProof
import RicciFlow.Bamler.Structure.SplitRadialConeStructure

/-! # The compatible at-age cone charts with the cone theorem discharged

`codimTwoConeRadialChartsAtAgeCompatGen_of_children` with `hB` supplied by Lane C's
`splitRadialConeStructure`. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The compatible at-age cone charts over the compatible regular-slice data alone. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_closed {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeCompatStatementGen.{u} E n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeCompatGen_of_children hA (splitRadialConeStructure n)

end RicciFlow.Bamler.Structure
