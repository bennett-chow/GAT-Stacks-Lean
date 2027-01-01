/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioCentreProof

/-! # RowRadiusRatio′ over the radial local lower bound alone

`codimTwoTdrrmRatioCentreProximity` is proved, so RowRadiusRatio′ rests only on
`CodimTwoTdrrmRatioRadialLocalLowerStatementGen`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **RowRadiusRatio′ over the radial local lower bound.** -/
theorem codimTwoTdrrmRowRadiusRatio'_of_localLower {n : ℕ}
    (hC : CodimTwoTdrrmRatioRadialLocalLowerStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_centre_localLower codimTwoTdrrmRatioCentreProximity hC

end RicciFlow.Bamler.Structure
