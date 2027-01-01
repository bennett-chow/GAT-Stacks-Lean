/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV8
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupClosed
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordPDEProof
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffSmoothProof
import RicciFlow.Bamler.Structure.CentredChartCoordEllipticProof
import RicciFlow.Bamler.Structure.CentredChartFamilyJetBoundChildren
import RicciFlow.Analysis.Heat.DriftParabolicInteriorChildren
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren
import RicciFlow.Bamler.Structure.CentredLimitTieSpaceTimeSliceChildren
import RicciFlow.Bamler.Structure.SpaceTimeCoordJointLimitProof
import RicciFlow.Bamler.Structure.CentredLimitTieIdentitiesProof
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingPrime
import RicciFlow.Bamler.Structure.ChartSliceIdentitiesLimitProof
import RicciFlow.Bamler.Structure.CentredLimitSplitTieProof
import RicciFlow.Bamler.Structure.CentredLimitSplitPointwiseProof
import RicciFlow.Bamler.Structure.CentredLimitRowKernelTransferProof
import RicciFlow.Bamler.Structure.CentredLimitSplitDenseExtendChildren
import RicciFlow.Bamler.Structure.CentredLimitSplitRowDistanceProof
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftChildren
import RicciFlow.Bamler.Structure.CentredLimitFiberFloorLimitProof
import RicciFlow.Bamler.Structure.RegularLevelSmoothPathProof
import RicciFlow.Bamler.Structure.CentredLimitCentreCaptureProof
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftCoreChildren
import RicciFlow.Bamler.Structure.ChartwiseFiberPathLiftEuclideanProof
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren
import RicciFlow.Bamler.Structure.SliceSplitIdentitiesProof
import RicciFlow.Bamler.Structure.CentredLimitSliceComponentSurvivalProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalClosed

/-! # Proposition 17.1 at `n = 4`: the frontier at the deep leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1.
`prop171Gen_four_of_sixLeaves` (`Prop171FourFrontierV8.lean`) takes Lane A's 7a-1 `htie`,
7a-2 `hid`, 7a-3 `htube`, 7a-4 `hfloor`. Their subtrees are now proved down to eight open
Lane A leaves, so the four A binders are replaced by those leaves:
* 7a-2 rests on the space-time slice child (7a-2(i)′), which rests on the chart family, the
  jet bound and the coordinate PDE. The PDE's open children are `hheat` (HeatDrift) and
  `hcoeff` (CoeffBound). The coordinate sup bound, the generic drift-parabolic estimate, the
  joint limit, the base kernel floor and the closedness of the slice identities are proved.
* 7a-4 rests on 7a-2 and the slice child. The fiber lift core is proved
  (`chartwiseFiberPathLift`), and so are the regular level path and centre capture.
* 7a-1 rests on DenseExtend's `hgrad` (GradBound). DenseReach and RowDistance
  (`centredLimitSplitRowDistance`) are proved, and smoothness comes from the slice child.
* 7a-3 rests on `hfl`, `hcov`, `hball`, `htube`, `hprop`. The slice split identities are
  proved, and Lane C's P2 comes from 7a-4. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **7a-2(i)′, the space-time slice child, over the two open PDE leaves.** -/
theorem centredLimitTieSpaceTimeSlice_of_pdeLeaves
    (hheat : CentredChartCoordHeatDriftStatement.{u} E)
    (hcoeff : CentredChartCoordCoeffBoundStatement.{u} E) :
    CentredLimitTieSpaceTimeSliceStatement.{u} E :=
  centredLimitTieSpaceTimeSlice_of_family_joint
    (centredLimitSpaceTimeChartFamily_of_jetBound
      (centredChartFamilyJetBound_of_children centredChartFamilyCoordSup
        (centredChartFamilyCoordPDE_of_children hheat centredChartCoordCoeffSmooth hcoeff
          centredChartCoordElliptic)
        RicciFlow.Analysis.Heat.DriftParabolic.driftParabolicJetFromSup))
    spaceTimeCoordJointLimit

/-- **7a-2 over the space-time slice child.** -/
theorem centredLimitTieIdentities_of_slice
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E) :
    CentredLimitTieIdentitiesStatement.{u} E :=
  centredLimitTieIdentities_of_children
    (centredLimitTieSpaceTime_of_kernelFloor centredBaseKernelFloor hS) chartSliceIdentitiesLimit

/-- **7a-4 over the space-time slice child.** -/
theorem centredLimitFiberFloorLimit_of_slice
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E) :
    CentredLimitFiberFloorLimitStatement.{u} E :=
  centredLimitFiberFloorLimit_of_lift
    (centredLimitFiberLift_of_children (centredLimitTieIdentities_of_slice hS) hS
      regularLevelSmoothPath centredLimitCentreCapture
      (centredLimitFiberLiftCore_of_lift chartwiseFiberPathLift))

/-- **7a-1 over the slice child and the open DenseExtend leaf.** -/
theorem centredLimitSplitTie_of_leaves
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E)
    (hgrad : CentredLimitSplitGradBoundStatement.{u} E) :
    CentredLimitSplitTieStatement.{u} E :=
  centredLimitSplitTie_of_children
    (centredLimitSplitPointwise_of_children (centredLimitSplitDenseReach E)
      (centredLimitSplitDenseExtend_of_children hgrad centredLimitSplitRowDistance))
    (centredLimitSplitSmooth_of_spaceTimeSlice hS)

/-- **7a-3 over the slice child and its five open leaves.** -/
theorem centredLimitFiberTube_of_leaves
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E)
    (hfl : CentredLimitSliceFiberFloorStatement.{u} E)
    (hcov : CentredLimitSliceComponentChartCoverStatement.{u} E)
    (hball : SliceHalfRadiusBallChartStatement.{u})
    (htube : ParallelLevelTubeStatement.{u})
    (hprop : RetractionProperLevelStatement.{u}) :
    CentredLimitFiberTubeStatement.{u} E :=
  centredLimitFiberTube_of_children (centredLimitTieIdentities_of_slice hS) sliceSplitIdentities
    hfl
    (centredLimitSliceComponentSurvival_of_component
      (centredLimitComponentForwardSurvival_of_floor (centredLimitFiberFloorLimit_of_slice hS))
      hcov hball)
    htube hprop

/-- **Proposition 17.1 at `n = 4` over the current ten leaves.** Owners: A for `hheat`,
`hcoeff` (7a-2 PDE), `hgrad` (7a-1), `hfl`, `hcov`, `hball`, `htube`, `hprop`
(7a-3); C for `hprod` (7b); B for `hDevWA`. -/
theorem prop171Gen_four_of_tenLeaves
    (hheat : CentredChartCoordHeatDriftStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcoeff : CentredChartCoordCoeffBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hgrad : CentredLimitSplitGradBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hfl : CentredLimitSliceFiberFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcov : CentredLimitSliceComponentChartCoverStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hball : SliceHalfRadiusBallChartStatement.{0})
    (htube : ParallelLevelTubeStatement.{0})
    (hprop : RetractionProperLevelStatement.{0})
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  have hS := centredLimitTieSpaceTimeSlice_of_pdeLeaves hheat hcoeff
  prop171Gen_four_of_sixLeaves (centredLimitSplitTie_of_leaves hS hgrad)
    (centredLimitTieIdentities_of_slice hS)
    (centredLimitFiberTube_of_leaves hS hfl hcov hball htube hprop)
    (centredLimitFiberFloorLimit_of_slice hS) hprod hDevWA

end RicciFlow.Bamler.Structure
