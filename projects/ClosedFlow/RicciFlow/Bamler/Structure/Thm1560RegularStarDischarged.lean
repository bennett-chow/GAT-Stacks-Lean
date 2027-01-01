/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.Thm1560StarLowerBound
import RicciFlow.Bamler.Structure.Thm1560LimitGaussianClosed
import RicciFlow.Bamler.Structure.Thm1560VolumeBoundsClosed
import RicciFlow.Bamler.Structure.Thm1569BackwardNonSurvivorNullProof

/-! # Theorems 15.60 and 15.69 with `ℛ ⊆ ℛ*` discharged

Lane B proved `nashSmallScaleLowerBound'_proved` and `limitRowRegularStar` outright
(`LimitRowRegularStarProved.lean`). This file adds siblings (add-only) of the Lane A consumers
of `NashSmallScaleLowerBoundStatement'` and `LimitRowRegularStarStatement` with that binder
discharged. Six Theorem 15.60 children become unconditional.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The small-scale lower bound in the binder form used by the `_of_lowerBound` siblings. -/
theorem nashSmallScaleLowerBound'_all :
    ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E := by
  intro _
  exact nashSmallScaleLowerBound'_proved E

/-! ## Unconditional -/

theorem thm1560RegularBeforePole_closed : Thm1560RegularBeforePoleStatement.{u} E :=
  thm1560RegularBeforePole (limitRowRegularStar E)

theorem thm1560RegularKernelApprox_closed : Thm1560RegularKernelApproxStatement.{u} E :=
  thm1560RegularKernelApprox_of_lowerBound nashSmallScaleLowerBound'_all

theorem thm1560LimitGaussianUpper_closed : Thm1560LimitGaussianUpperStatement.{u} E :=
  thm1560LimitGaussianUpper_of_lowerBound nashSmallScaleLowerBound'_all

theorem thm1560LimitGaussianUpperPStar_closed : Thm1560LimitGaussianUpperPStarStatement.{u} E :=
  thm1560LimitGaussianUpperPStar_of_lowerBound nashSmallScaleLowerBound'_all

theorem thm1560PStarCellSliceVolume_closed : Thm1560PStarCellSliceVolumeStatement.{u} E :=
  thm1560PStarCellSliceVolume_of_lowerBound nashSmallScaleLowerBound'_all

theorem thm1560PStarSliceVolumeFinite_closed : Thm1560PStarSliceVolumeFiniteStatement.{u} E :=
  thm1560PStarSliceVolumeFinite_of_lowerBound nashSmallScaleLowerBound'_all

/-! ## With the remaining children -/

theorem thm1560LimitCutoff_closed {n Δ : ℕ} (hrad : Thm1560LimitRadiusStatement.{u} E n Δ)
    (hsm : Thm1560CutoffSmoothingStatement.{u}) : Thm1560LimitCutoffStatement.{u} E n Δ :=
  thm1560LimitCutoff_of_lowerBound hrad hsm nashSmallScaleLowerBound'_all

theorem thm1560WindowNull_closed {n Δ : ℕ} (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E) : Thm1560WindowNullStatement.{u} E n Δ :=
  thm1560WindowNull_of_lowerBound hcov hsel nashSmallScaleLowerBound'_all

theorem thm1560LocalSurvival_closed {n Δ : ℕ} (hrad : Thm1560WindowRadiusStatement.{u} E)
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E) :
    Thm1560LocalSurvivalStatement.{u} E n Δ :=
  thm1560LocalSurvival_of_lowerBound hrad hcov hsel nashSmallScaleLowerBound'_all

theorem thm1560RicciFlat_of_glue_closed (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E) :
    Thm1560RicciFlatStatement.{u} E :=
  thm1560RicciFlat_of_glue_lowerBound hglue nashSmallScaleLowerBound'_all

theorem thm1560RicciFlat_of_localCharts_closed (hlc : LimitRowLocalChartsAlongStatement.{u} E) :
    Thm1560RicciFlatStatement.{u} E :=
  thm1560RicciFlat_of_localCharts_lowerBound hlc nashSmallScaleLowerBound'_all

theorem thm1560KernelIdentity_of_localCharts_closed
    (hlc : LimitRowLocalChartsAlongStatement.{u} E)
    (hW : Thm1560KernelWeakLeftChartStatement.{u} E) : Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_localCharts_lowerBound hlc nashSmallScaleLowerBound'_all hW

theorem thm1560SlabRadiusVolume_closed {n Δ : ℕ}
    (hbig : Thm1560SlabRadiusLargeDeltaStatement.{u} E n Δ) :
    Thm1560SlabRadiusVolumeStatement.{u} E n Δ :=
  thm1560SlabRadiusVolume_of_lowerBound hbig nashSmallScaleLowerBound'_all

theorem thm1560SlabRadiusSuperlevelVolume_closed
    (hc : Thm1560RowBallChartTransferStatement.{u} E) :
    Thm1560SlabRadiusSuperlevelVolumeStatement.{u} E :=
  thm1560SlabRadiusSuperlevelVolume_of_lowerBound nashSmallScaleLowerBound'_all hc

theorem thm1569BackwardNonSurvivorNull_closed {n Δ : ℕ}
    (hcut : Thm1569LimitCutoffStatement.{u} E n Δ)
    (hmass : Thm1569BackwardCutoffMassStatement.{u} E n Δ) :
    Thm1569BackwardNonSurvivorNullStatement.{u} E n Δ :=
  thm1569BackwardNonSurvivorNull (limitRowRegularStar E) hcut hmass

theorem thm1569Completeness_of_cutoff_closed {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hcut : Thm1569LimitCutoffStatement.{u} E n Δ)
    (hmass : Thm1569BackwardCutoffMassStatement.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement.{u} E n Δ)
    (hA : Thm1569EndpointLimitStatement.{u} E n Δ) :
    Thm1569CompletenessStatement.{u} E n Δ :=
  thm1569Completeness_of_cutoff hcov (limitRowRegularStar E) hcut hmass hT hA

end RicciFlow.Bamler.Structure
