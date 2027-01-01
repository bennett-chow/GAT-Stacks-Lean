/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowsNoEarlyDeathKernelIntegralProof
import RicciFlow.Bamler.Structure.LimitRowStarDensityReproductionLowerProof
import RicciFlow.Bamler.Structure.LimitRowRadiusW1TransportRegularProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideKernelW1Proof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabRowsAlmostStaticProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreLocateProof
import RicciFlow.Bamler.Structure.SpineSweep

/-! # Glue: `L3-W-V` proved, and its consumers (job J192)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_static`
(l.5515–5519) and Claim `Cl_x_pp_no_expansion` (l.7240–7294). Glue only, no new mathematics.

* `limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity` (`L3-W-V`): child (a)
  `limitRowStarDensityReproductionLower` (J180) and child (b) `limitRowsNoEarlyDeathKernelIntegral`
  (J179), through `limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity_of_reproductionLower`.
* Unconditional `L3-W`, `L34-W`, `K′-C`, `K′` (J167's `_of_density`), `LR-P′` and `LR-PF′`
  (J176's `_of_density`).
* `weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab`: the frozen (PW-P) over (PW-S) alone.
* One level up: (IG-PW) over (PW-S) alone, and hDevWA over J111's sweep leaves without `hLoc`
  (J113) and `hPWP`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`L3-W-V`, proved** from child (a) (J180) and child (b) (J179). -/
theorem limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity :
    LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E :=
  limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity_of_reproductionLower
    limitRowStarDensityReproductionLower

/-- **`L3-W`, proved.** -/
theorem limitRowRadiusW1WindowSurvival' : LimitRowRadiusW1WindowSurvivalStatement'.{u} E :=
  limitRowRadiusW1WindowSurvival'_of_density limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity

/-- **`L34-W`, proved.** -/
theorem limitRowRadiusW1WindowSurvivalChart' :
    LimitRowRadiusW1WindowSurvivalChartStatement'.{u} E :=
  limitRowRadiusW1WindowSurvivalChart'_of_density
    limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity

/-- **`K′-C`, proved.** -/
theorem limitRowRadiusW1PointCapture' : LimitRowRadiusW1PointCaptureStatement'.{u} E :=
  limitRowRadiusW1PointCapture'_of_density limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity

/-- **`K′`, proved.** -/
theorem limitRowRadiusW1PointKernel' : LimitRowRadiusW1PointKernelStatement'.{u} E :=
  limitRowRadiusW1PointKernel'_of_density limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity

/-- **(LR-P′), proved.** -/
theorem limitRowRadiusW1PointLimit' : LimitRowRadiusW1PointLimitStatement'.{u} E :=
  limitRowRadiusW1PointLimit'_of_density limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity

/-- **(LR-PF′), proved.** -/
theorem limitRowRadiusW1PotentialFloor' : LimitRowRadiusW1PotentialFloorStatement'.{u} E :=
  limitRowRadiusW1PotentialFloor'_of_density limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity

/-- **The frozen (PW-P) over (PW-S) alone**: (PW-R) and (PW-W) from (PW-S), the slab rows
(J117) and `L3-W-V` proved. -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWidePotential_of_density
    (weakBckwdsDevNoExpansionCurvPastWideRadius_of_slab hslab)
    (weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slabOnly hslab)
    weakBckwdsDevSlabRowsAlmostStatic limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity

/-- **(IG-PW) over (PW-S) alone.** -/
theorem weakBckwdsDevNoExpansionCurvPastWide_of_slabOnly
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWide_of_slab_widePotential hslab
    (weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab hslab)

/-- **hDevWA over J111's sweep leaves without `hLoc` and `hPWP`**: `hLoc` is
`weakBckwdsDevWideSlabCentreLocate` (J113) and `hPWP` comes from (PW-S), itself from `hWC`,
`hDrift` and `hLoc` (`weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep`). -/
theorem weakBckwdsFlatDevelopmentWA_of_sweepSlab
    (hWC : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E)
    (hDrift : WeakBckwdsDevWideSlabCentreDriftStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hCapRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E)
    (hFarConc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hLipScalar : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s))
    (hLipTrace : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s))
    (hLipBracket : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s))
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hKDTime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E)
    (hLapTime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_sweep hWC hDrift weakBckwdsDevWideSlabCentreLocate
    (weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab
      (weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep hWC hDrift
        weakBckwdsDevWideSlabCentreLocate))
    hSC hCapRow hFarConc hFarCoord hLipScalar hLipTrace hLipBracket hVol hKDTime hLapTime

end RicciFlow.Bamler.Structure
