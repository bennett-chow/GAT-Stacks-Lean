/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV12
import RicciFlow.Bamler.Structure.SliceHalfRadiusBallChartProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeFiberProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeBallProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeRetractionProof

/-! # Proposition 17.1 at `n = 4` over two leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1 (`Prop171StatementGen 4`).
The tube leaf `ParallelLevelTubeStatement` is proved from its three proved children
(`parallelLevelTube`), and the half-radius ball chart `sliceHalfRadiusBallChart` is proved, so
`prop171Gen_four_of_tubeLeaves` (V12) leaves only `hprod` (C) and `hDevWA` (B). -/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **The parallel level tube** (`htube`), with no hypotheses. -/
theorem parallelLevelTube : ParallelLevelTubeStatement.{u} :=
  parallelLevelTube_of_children parallelLevelTubeFiber parallelLevelTubeRetraction
    parallelLevelTubeBall

/-- **Proposition 17.1 at `n = 4` over two leaves:** `hprod` (C) and `hDevWA` (B). -/
theorem prop171Gen_four_of_twoLeaves
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_tubeLeaves sliceHalfRadiusBallChart parallelLevelTube hprod hDevWA

end RicciFlow.Bamler.Structure
