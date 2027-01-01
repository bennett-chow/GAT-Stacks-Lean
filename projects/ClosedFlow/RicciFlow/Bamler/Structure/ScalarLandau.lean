/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowCurvatureInterpolationChildren
import RicciFlow.Bamler.Structure.ScalarLandauCore

/-! # Child I1a discharged: `ScalarLandauStatement`

The frozen statement of `RowCurvatureInterpolationChildren.lean` is the pure real-analysis
theorem `scalarLandau_core` of `ScalarLandauCore.lean`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Child I1a holds:** the scalar Landau inequality on an interval. -/
theorem scalarLandauStatement : ScalarLandauStatement :=
  fun f f₁ f₂ τ η K hτ hf hf₁ hη hK ↦ scalarLandau_core f f₁ f₂ τ η K hτ hf hf₁ hη hK

end RicciFlow.Bamler.Structure
