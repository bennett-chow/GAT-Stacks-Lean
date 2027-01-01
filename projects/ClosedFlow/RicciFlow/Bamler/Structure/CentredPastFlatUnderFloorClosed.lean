/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatUnderFloorProof
import RicciFlow.Bamler.Structure.RowBackwardShiBoundProof
import RicciFlow.Bamler.Structure.RowCurvatureInterpolationProved

/-! # `CentredPastFlatUnderFloorStatement` over its one open child

The two generic children of `centredPastFlatUnderFloor_of_children` are proved:
`rowBackwardShiBound` and `rowCurvatureInterpolation` (lane B). The remaining binder is
`CentredPastSmallCurvatureUnderFloorStatement` (lane A).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `CentredPastFlatUnderFloorStatement` over the small-curvature child alone. -/
theorem centredPastFlatUnderFloor_of_smallCurvature
    (hsmall : CentredPastSmallCurvatureUnderFloorStatement.{u} E) :
    CentredPastFlatUnderFloorStatement.{u} E :=
  centredPastFlatUnderFloor_of_children hsmall rowBackwardShiBound rowCurvatureInterpolation

end RicciFlow.Bamler.Structure
