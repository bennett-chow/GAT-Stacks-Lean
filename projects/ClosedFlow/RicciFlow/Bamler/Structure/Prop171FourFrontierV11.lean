/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV10
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffBoundJetProof
import RicciFlow.Bamler.Structure.CentredLimitSplitGradPointwiseProof

/-! # Proposition 17.1 at `n = 4`: the frontier after CoeffBound and GradBound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1.
`prop171Gen_four_of_eightLeaves` (`Prop171FourFrontierV10.lean`) takes `hcoeff` and `hgrad`.
`hcoeff` is now proved (`centredChartCoordCoeffBound`). `hgrad` (7a-1) follows from the
space-time chart family (`centredLimitSplitGradBound_of_chartFamily`), which rests on the jet
bound and hence on `hheat` alone. So Proposition 17.1 at `n = 4` rests on the six leaves
below. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The space-time chart family (7a-2(a)) over HeatDrift alone.** -/
theorem centredLimitSpaceTimeChartFamily_of_heat
    (hheat : CentredChartCoordHeatDriftStatement.{u} E) :
    CentredLimitSpaceTimeChartFamilyStatement.{u} E :=
  centredLimitSpaceTimeChartFamily_of_jetBound
    (centredChartFamilyJetBound_of_children centredChartFamilyCoordSup
      (centredChartFamilyCoordPDE_of_children hheat centredChartCoordCoeffSmooth
        centredChartCoordCoeffBound centredChartCoordElliptic)
      RicciFlow.Analysis.Heat.DriftParabolic.driftParabolicJetFromSup)

/-- **Proposition 17.1 at `n = 4` over the current six leaves.** Owners: A for `hheat` (7a-2
PDE), `hball`, `htube`, `hprop` (7a-3); C for `hprod` (7b); B for `hDevWA`. -/
theorem prop171Gen_four_of_heatLeaves
    (hheat : CentredChartCoordHeatDriftStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hball : SliceHalfRadiusBallChartStatement.{0})
    (htube : ParallelLevelTubeStatement.{0})
    (hprop : RetractionProperLevelStatement.{0})
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_eightLeaves hheat centredChartCoordCoeffBound
    (centredLimitSplitGradBound_of_chartFamily (centredLimitSpaceTimeChartFamily_of_heat hheat))
    hball htube hprop hprod hDevWA

end RicciFlow.Bamler.Structure
