/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitParallelTranslation
import RicciFlow.Analysis.ODE.FlowSmoothDependenceFD

/-! # The local translation action of parallel coordinates, over the radial child only

`parallelCoordinatesTranslation_of_radial` (`ConeLimitParallelTranslation.lean`) rests on two
children. Its core `parallelCoordinatesTranslation_of_radial_of_flowAt` uses smooth dependence
on initial data only in finite dimension (in fact only in `ℝ⁴ × ℝᵏ`), where
`flowSmoothDependenceFD` proves it. So `ParallelCoordinatesTranslationStatement k` rests on
the radial child alone.
-/

set_option autoImplicit false
noncomputable section
universe u
namespace RicciFlow.Bamler.Structure

/-- **`ParallelCoordinatesTranslationStatement`, over the radial child alone.** The flow child
of `parallelCoordinatesTranslation_of_radial` is discharged in finite dimension. -/
theorem parallelCoordinatesTranslation_of_radialChild {k : ℕ}
    (hrad : ParallelRadialFlowTranslationStatement.{u} k) :
    ParallelCoordinatesTranslationStatement.{u} k :=
  parallelCoordinatesTranslation_of_radial_of_flowAt
    RicciFlow.Analysis.ODE.flowSmoothDependenceFD.{0} hrad

end RicciFlow.Bamler.Structure
