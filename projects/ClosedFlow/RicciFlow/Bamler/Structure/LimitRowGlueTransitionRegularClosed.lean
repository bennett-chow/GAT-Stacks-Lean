/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionRegular
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionSmoothChart
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionSliceCInf
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionJointCInf

/-! # Regularity of the glue transitions over two generic isometry facts

Bamler II, Theorem 9.21(a), (b); Hamilton 1995, §4. `limitRowGlueTransitionRegular_of_children`
over the proved smoothness `limitRowGlueTransitionSmooth`, the slice step over
`IsometryDerivBoundsStatement` and the joint step over `ParamIsometryCInfConvergenceStatement`;
both remaining inputs are Euclidean statements about isometries between `C^∞`-convergent metrics.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Regularity of the glue transitions**, over the two generic isometry children. -/
theorem limitRowGlueTransitionRegular_of_isometry
    (hb : RicciFlow.Analysis.IsometryDerivBoundsStatement)
    (hiso : RicciFlow.Analysis.ParamIsometryCInfConvergenceStatement) :
    LimitRowGlueTransitionRegularStatement.{u} E :=
  limitRowGlueTransitionRegular_of_children limitRowGlueTransitionSmooth
    (limitRowGlueTransitionSliceCInf_of_isometryBounds E hb)
    (limitRowGlueTransitionJointCInf_of_paramIsometry E hiso)

end RicciFlow.Bamler.Structure
