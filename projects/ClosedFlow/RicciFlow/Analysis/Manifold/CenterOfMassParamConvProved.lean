/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamFarEnergy
import RicciFlow.Analysis.Manifold.CenterOfMassParamArgmin
import RicciFlow.Analysis.Manifold.CenterOfMassParamConvGlue
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqConv
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqInv
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqFlowExist
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqSeqMinFast
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqFastInterp

/-! # G2 (parametrized centre-of-mass convergence), proved

The importable headline for consumers (`LocalGlued` and the hBoot glue chain). This file only
composes proved pieces, and replaces the glue that previously lived in the audit files
`Checks/ClaudeC/A1Audit00{1,3,4,5}.lean` and `G2LocalAudit001.lean`:

* `g2FastInterp` (fast-subsequence C^∞ interpolation) gives M4,
  `G2SeqGeodesicMinimizingStatement` (`g2SeqGeodesicMinimizing_of_fast`);
* `g2SeqGeodFlow` (M1′) and M4 give uniform normal coordinates (`g2NormalCoord_of_flow`),
  hence A1, `G2DistSqConvStatement` (`g2DistSqConv_of_normal`);
* A1, `convArgmin` and `g2FarEnergy` give the local statement
  (`paramCenterOfMassConvLocal_of_children`), hence G2 (`paramCenterOfMassConvergence_of_local`).
-/

set_option autoImplicit false

namespace RicciFlow.Analysis.Manifold

/-- **M4, proved.** -/
theorem g2SeqGeodesicMinimizing : G2SeqGeodesicMinimizingStatement :=
  g2SeqGeodesicMinimizing_of_fast g2FastInterp

/-- **A1, proved.** -/
theorem g2DistSqConv : G2DistSqConvStatement :=
  g2DistSqConv_of_normal (g2NormalCoord_of_flow g2SeqGeodFlow g2SeqGeodesicMinimizing)

/-- **Local G2, proved.** -/
theorem paramCenterOfMassConvLocal : ParamCenterOfMassConvLocalStatement :=
  paramCenterOfMassConvLocal_of_children (g2LocalBranch_of_children g2DistSqConv convArgmin)
    g2FarEnergy

/-- **G2, proved: parametrized centre-of-mass convergence.** -/
theorem paramCenterOfMassConvergence : ParamCenterOfMassConvergenceStatement :=
  paramCenterOfMassConvergence_of_local paramCenterOfMassConvLocal

end RicciFlow.Analysis.Manifold
