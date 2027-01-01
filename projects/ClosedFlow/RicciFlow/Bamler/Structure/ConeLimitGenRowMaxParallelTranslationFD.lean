/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelTranslation
import RicciFlow.Analysis.ODE.FlowSmoothDependenceFD

/-! # The local translation action of parallel coordinates, over the radial child only

Dimension-`n` port (Lane C) of `ConeLimitParallelTranslationFD`: `𝓡 4`, `Fin 4`, `4 - k` become
`𝓡 n`, `Fin n`, `n - k`; declarations carry the suffix `Gen` (namespace `ParallelRadialGen`).

`parallelCoordinatesTranslation_of_radialGen` (`ConeLimitParallelTranslation.lean`) rests on two
children. Its core `parallelCoordinatesTranslation_of_radial_of_flowAtGen` uses smooth dependence
on initial data only in finite dimension (in fact only in `ℝ⁴ × ℝᵏ`), where
`flowSmoothDependenceFD` proves it. So `ParallelCoordinatesTranslationStatementGen' k` rests on
the radial child alone.
-/

set_option autoImplicit false
noncomputable section
universe u
namespace RicciFlow.Bamler.Structure

/-- **`ParallelCoordinatesTranslationStatementGen'`, over the radial child alone.** The flow child
of `parallelCoordinatesTranslation_of_radialGen` is discharged in finite dimension. -/
theorem parallelCoordinatesTranslation_of_radialChildGen {n k : ℕ}
    (hrad : ParallelRadialFlowTranslationStatementGen'.{u} n k) :
    ParallelCoordinatesTranslationStatementGen'.{u} n k :=
  parallelCoordinatesTranslation_of_radial_of_flowAtGen
    RicciFlow.Analysis.ODE.flowSmoothDependenceFD.{0} hrad

end RicciFlow.Bamler.Structure
