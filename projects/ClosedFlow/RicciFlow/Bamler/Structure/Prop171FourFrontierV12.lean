/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV11
import RicciFlow.Bamler.Structure.CentredChartCoordHeatDriftProof
import RicciFlow.Bamler.Structure.RetractionProperLevelProof

/-! # Proposition 17.1 at `n = 4`: 7a-1, 7a-2 and 7a-4 proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1.
With HeatDrift proved (`centredChartCoordHeatDrift`), the space-time chart family, the slice
child 7a-2(i)′, child 7a-2 (`hid`), child 7a-4 (`hfloor`) and child 7a-1 (`htie`) hold with
no hypotheses. With `retractionProperLevel_proved`, child 7a-3 rests on `hball` and `htube`
alone. So Proposition 17.1 at `n = 4` rests on the four leaves below. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The space-time chart family (7a-2(a)), proved.** -/
theorem centredLimitSpaceTimeChartFamily : CentredLimitSpaceTimeChartFamilyStatement.{u} E :=
  centredLimitSpaceTimeChartFamily_of_heat centredChartCoordHeatDrift

/-- **The space-time slice child 7a-2(i)′, proved.** -/
theorem centredLimitTieSpaceTimeSlice : CentredLimitTieSpaceTimeSliceStatement.{u} E :=
  centredLimitTieSpaceTimeSlice_of_pdeLeaves centredChartCoordHeatDrift centredChartCoordCoeffBound

/-- **Child 7a-2, proved.** -/
theorem centredLimitTieIdentities : CentredLimitTieIdentitiesStatement.{u} E :=
  centredLimitTieIdentities_of_slice centredLimitTieSpaceTimeSlice

/-- **Child 7a-4, proved.** -/
theorem centredLimitFiberFloorLimit : CentredLimitFiberFloorLimitStatement.{u} E :=
  centredLimitFiberFloorLimit_of_slice centredLimitTieSpaceTimeSlice

/-- **Child 7a-1, proved.** -/
theorem centredLimitSplitTie : CentredLimitSplitTieStatement.{u} E :=
  centredLimitSplitTie_of_leaves centredLimitTieSpaceTimeSlice
    (centredLimitSplitGradBound_of_chartFamily centredLimitSpaceTimeChartFamily)

/-- **Proposition 17.1 at `n = 4` over the current four leaves.** Owners: A for `hball` and
`htube` (7a-3); C for `hprod` (7b); B for `hDevWA`. -/
theorem prop171Gen_four_of_tubeLeaves
    (hball : SliceHalfRadiusBallChartStatement.{0})
    (htube : ParallelLevelTubeStatement.{0})
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  prop171Gen_four_of_heatLeaves centredChartCoordHeatDrift hball htube
    retractionProperLevel_proved hprod hDevWA

end RicciFlow.Bamler.Structure
