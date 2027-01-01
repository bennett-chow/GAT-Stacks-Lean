/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureSubconvergeBridge
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved

/-!
# The capture compactness child, closed

`LimitRowAlongCaptureSubconvergeStatement E` holds outright: the bridge
`limitRowAlongCaptureSubconverge_of_subconverge'` applied to Lane C's proved
`limitRowRegularScaleSubconverge'` (over `limitRowRegularScalePointLimit'`).

This is a leaf file: nothing in the `PointLimit′` or `WindowCapture′` proofs imports it.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Capture subconvergence** (the compactness child of 9.31-along capture), no hypotheses. -/
theorem limitRowAlongCaptureSubconverge : LimitRowAlongCaptureSubconvergeStatement.{u} E :=
  limitRowAlongCaptureSubconverge_of_subconverge' limitRowRegularScaleSubconverge'

end RicciFlow.Bamler.Structure
