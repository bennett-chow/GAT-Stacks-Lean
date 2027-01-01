/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreClosedV2
import RicciFlow.Bamler.Structure.CentredChartKernelHarnackProof
import RicciFlow.Bamler.Structure.CaloricLaplacianInteriorBoundProof
import RicciFlow.Bamler.Structure.CentredPastFlatLimitChartsProof
import RicciFlow.Bamler.Structure.CentredPastFlatDevelopingChartsProof
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjectiveProof
import RicciFlow.Bamler.Structure.PullbackCoincidenceRigidityPrime
import RicciFlow.Bamler.Structure.FlatWindowSliceCoefficientsProof
import RicciFlow.Bamler.Structure.PastSliceEntropyShiftProof
import RicciFlow.Bamler.Structure.SliceExpInjectivityOfEntropyProof
import RicciFlow.Bamler.Structure.NearlyFlatExpChartsProof
import RicciFlow.Bamler.Structure.PastWindowOfSliceProof
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayProof
import RicciFlow.Bamler.Structure.CentredPastFlatUnderFloorClosed
import RicciFlow.Bamler.Structure.CentredPastRadiusFloorProof
import RicciFlow.Bamler.Structure.RowRadiusFloorOfCurvatureBoundProof
import RicciFlow.Bamler.Structure.RowBackwardBallInPastBallProof
import RicciFlow.Bamler.Structure.CentredPastFlatLimitCoreChildren
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.Structure.CentredPoleForwardEntropyProof
import RicciFlow.Bamler.Structure.TwoSplitRicciFlatFlatnessProof
import RicciFlow.Bamler.Structure.Prop161Proved
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoConeDischarged
import RicciFlow.Bamler.Structure.PullbackCoincidenceRigidityProof
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved

/-! # `hLim` over the currently open leaves, version 2

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.
Same assembly as `CentredSplitStaticEntropyLimitCurrentLeaves.lean`, with four more pieces
plugged in:

* Prop 16.1 by `epsRegCodimTwoDomain` (`Prop161Proved.lean`, hypothesis-free);
* `Lem_weak_bckwds_pseudo` through `centredSplitStaticEntropyLimit_of_dev`
  (`LemWeakBckwdsPseudoConeDischarged.lean`, the cone engine discharged, the same route as
  `lemWeakBckwdsPseudoWA_of_dev`), so the `hWeak` binder becomes its `hDev` child;
* the injectivity rigidity leaf by `pullbackCoincidenceRigidity'`
  (`PullbackCoincidenceRigidityProof.lean`), importable since the duplicate
  `Manifold.eVariationOn_le_pathELength` was removed from `LengthSpaceRiemannian.lean`;
* adapter child 4 by `centredLimitPastSplitting_of_kernelFloor`
  (`LimitRowSliceEngineProved.lean`, Lane B; the slice engine is proved there as
  `limitRowSliceEngine`), so its binder becomes the kernel-floor child `hD`.

## Open leaves (the only hypotheses)

* `LimitRowSubseqSlabLimitStatement` (adapter child 2; A);
* `CentredLimitCentreClaimStatement` (adapter child 3; A);
* `CentredBaseKernelFloorStatement` (`hD`, child of adapter child 4; B);
* `CentredLimitPastRicciFlatStatement` (adapter child 5; A);
* `CentredLimitFlatComponentStatement` (adapter child 7; A);
* `LimitRowWorldlineTransportStatement` (adapter child 8; A);
* `CentredLimitBallCaptureStatement` (adapter child 9; A);
* `WeakBckwdsFlatDevelopmentWAStatement` (`hDev`, flat development; B).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, Nash-transfer or `hBoot` binder appears.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hLim` over the currently open leaves, version 2**, every dimension of `E`. -/
theorem centredSplitStaticEntropyLimit_of_currentLeaves_v2
    (hcpt : LimitRowSubseqSlabLimitStatement.{u} E)
    (hclaim : CentredLimitCentreClaimStatement.{u} E)
    (hD : CentredBaseKernelFloorStatement.{u} E)
    (hric : CentredLimitPastRicciFlatStatement.{u} E)
    (hcomp : CentredLimitFlatComponentStatement.{u} E)
    (hwl : LimitRowWorldlineTransportStatement.{u} E)
    (hcap : CentredLimitBallCaptureStatement.{u} E)
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E := by
  have hP161 : EpsRegCodimTwoDomainStatement.{u} E := epsRegCodimTwoDomain
  have hsplit : CentredLimitPastSplittingStatement.{u} E :=
    centredLimitPastSplitting_of_kernelFloor hD
  have hEnFloor : CentredPastEnlargedRadiusFloorStatement.{u} E :=
    centredPastEnlargedRadiusFloor_of_children centredPoleForwardEntropy hcpt hclaim hsplit hric
      twoSplitRicciFlatFlatness hcomp hwl hcap
  have hEnFlat : CentredPastEnlargedFlatUnderFloorStatement.{u} E :=
    centredPastEnlargedFlatUnderFloor_of_children centredPoleForwardEntropy hcpt hclaim hsplit
      hric twoSplitRicciFlatFlatness hcomp hwl hcap
  have hBound : CentredPastWindowCurvatureBoundStatement.{u} E :=
    centredPastWindowCurvatureBound_of_children hP161 hEnFloor
  have hSmall : CentredPastSmallCurvatureUnderFloorStatement.{u} E :=
    centredPastSmallCurvatureUnderFloor_of_children hP161 hEnFloor hEnFlat
      rowBackwardBallInPastBall
  have hFloor : CentredPastRadiusFloorStatement.{u} E :=
    centredPastRadiusFloor_of_children hBound rowRadiusFloorOfCurvatureBound
  have hUnder : CentredPastFlatUnderFloorStatement.{u} E :=
    centredPastFlatUnderFloor_of_smallCurvature hSmall
  have hDecay : CentredPastCurvatureDecayStatement.{u} E :=
    centredPastCurvatureDecay_of_children hFloor hUnder
  have hDev : CentredPastFlatDevelopingChartsStatement.{u} E :=
    centredPastFlatDevelopingCharts_of_children hDecay nearlyFlatExpCharts pastWindowOfSlice
  have hInjOn : CentredPastFlatChartsInjOnStatement.{u} E :=
    centredPastFlatChartsInjOn_of_children'
      (pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay hDecay)
      pastSliceEntropyShift sliceExpInjectivityOfEntropy flatWindowSliceCoefficients
      pullbackCoincidenceRigidity'
  have hA1 : CentredPastFlatLimitChartsStatement.{u} E :=
    centredPastFlatLimitCharts_of_children hDev (centredPastFlatChartsInjective_of_injOn hInjOn)
  exact centredSplitStaticEntropyLimit_of_dev centredChartKernelHarnack hA1
    (centredPolePastLaplacianBound_of_interior caloricLaplacianInteriorBound) hDevWA

/-- **`hLim` at `n = 4` over the currently open leaves, version 2**, in the form consumed by
`Cor172ChainBootClosed.lean`. -/
theorem centredSplitStaticEntropyLimit_four_of_currentLeaves_v2
    (hcpt : LimitRowSubseqSlabLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hclaim : CentredLimitCentreClaimStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hD : CentredBaseKernelFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hric : CentredLimitPastRicciFlatStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcomp : CentredLimitFlatComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hwl : LimitRowWorldlineTransportStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcap : CentredLimitBallCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_of_currentLeaves_v2 hcpt hclaim hD hric hcomp hwl hcap
    hDevWA

end RicciFlow.Bamler.Structure
