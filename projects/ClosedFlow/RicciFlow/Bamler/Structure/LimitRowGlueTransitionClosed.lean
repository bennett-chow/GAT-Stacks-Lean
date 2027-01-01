/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.ParamIsometryCInfMain
import RicciFlow.Analysis.Calculus.SolvedFieldCPConvergenceProof
import RicciFlow.Analysis.Calculus.IsometryDerivBounds
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionRegularClosed
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionMaps
import RicciFlow.Bamler.Structure.LimitRowGlueTransition
import RicciFlow.Bamler.Structure.LimitRowGlueNearPreimageLocal

/-! # The glue transitions (T), unconditionally

Bamler II, arXiv v2, Theorem 9.31 (journal Theorem 9.21); Hamilton 1995, §4. The parametrised
isometry statement is proved over the solved-field statement
(`paramIsometryCInfConvergence_of_solvedField`), which is proved
(`solvedFieldCPConvergence`). With the slice isometry bounds (`isometryDerivBounds`) and the
`C⁰` transitions (`limitRowGlueTransitionC0`), the transition statement (T) holds.

* `paramIsometryCInfConvergence`: `ParamIsometryCInfConvergenceStatement`.
* `limitRowGlueTransition`: `LimitRowGlueTransitionStatement E`.
-/

set_option autoImplicit false
noncomputable section
universe u uE

namespace RicciFlow.Analysis

/-- **Parametrised isometries with a time vector converge in `C^∞`**, unconditionally. -/
theorem paramIsometryCInfConvergence : ParamIsometryCInfConvergenceStatement :=
  paramIsometryCInfConvergence_of_solvedField Calculus.solvedFieldCPConvergence

end RicciFlow.Analysis

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The glue transitions (T)**, unconditionally. -/
theorem limitRowGlueTransition : LimitRowGlueTransitionStatement.{u} E :=
  limitRowGlueTransition_of_maps (limitRowGlueTransitionMaps_of_children limitRowGlueTransitionC0
    (limitRowGlueTransitionRegular_of_isometry E RicciFlow.Analysis.isometryDerivBounds
      RicciFlow.Analysis.paramIsometryCInfConvergence))

end RicciFlow.Bamler.Structure
