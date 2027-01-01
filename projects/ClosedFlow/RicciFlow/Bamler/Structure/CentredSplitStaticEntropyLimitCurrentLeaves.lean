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

/-! # `hLim` over the currently open leaves only

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.
Pure assembly of `centredSplitStaticEntropyLimit_closed_v2` with every proved piece plugged in:
`centredChartKernelHarnack`, `caloricLaplacianInteriorBound` (A2d-bound), the A1 chain
(developing charts over `nearlyFlatExpCharts`, `pastWindowOfSlice` and the curvature decay;
injectivity via the primed `centredPastFlatChartsInjOn_of_children'` with
`pastSliceEntropyShift`, `sliceExpInjectivityOfEntropy`, `flatWindowSliceCoefficients`,
the rigidity leaf below), the radius floor over `rowRadiusFloorOfCurvatureBound`, the
flat-under-floor node over `rowBackwardBallInPastBall`, and the adapter assemblies of
`CentredPastFlatLimitAdapterChildren.lean` with adapter children 1 (`centredPoleForwardEntropy`)
and 6 (`twoSplitRicciFlatFlatness`) plugged in.

## Open leaves (the only hypotheses)

* `EpsRegCodimTwoDomainStatement` (Prop 16.1, kept as a binder; C);
* `LimitRowSubseqSlabLimitStatement` (adapter child 2; A);
* `CentredLimitCentreClaimStatement` (adapter child 3; A);
* `CentredLimitPastSplittingStatement` (adapter child 4; A);
* `CentredLimitPastRicciFlatStatement` (adapter child 5; A);
* `CentredLimitFlatComponentStatement` (adapter child 7; A);
* `LimitRowWorldlineTransportStatement` (adapter child 8; A);
* `CentredLimitBallCaptureStatement` (adapter child 9; A);
* `LemWeakBckwdsPseudoStatement` (`Lem_weak_bckwds_pseudo`; C);
* `PullbackCoincidenceRigidityStatement'` (A). It is proved as `pullbackCoincidenceRigidity'`
  (`PullbackCoincidenceRigidityProof.lean`), but that module cannot be imported together with
  this chain: it imports `DifferentialGeometry.Geometry.Metric.Path.Variation`, which clashes
  with `RicciFlow.Topology.MetricSpace.LengthSpaceRiemannian` on
  `Manifold.eVariationOn_le_pathELength`. It stays a binder until that clash is removed.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, Nash-transfer or `hBoot` binder appears.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hLim` over the currently open leaves**, every dimension of `E`. -/
theorem centredSplitStaticEntropyLimit_of_currentLeaves
    (hP161 : EpsRegCodimTwoDomainStatement.{u} E)
    (hcpt : LimitRowSubseqSlabLimitStatement.{u} E)
    (hclaim : CentredLimitCentreClaimStatement.{u} E)
    (hsplit : CentredLimitPastSplittingStatement.{u} E)
    (hric : CentredLimitPastRicciFlatStatement.{u} E)
    (hcomp : CentredLimitFlatComponentStatement.{u} E)
    (hwl : LimitRowWorldlineTransportStatement.{u} E)
    (hcap : CentredLimitBallCaptureStatement.{u} E)
    (hWeak : LemWeakBckwdsPseudoStatement.{u} E)
    (hRig : PullbackCoincidenceRigidityStatement'.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E := by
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
      hRig
  have hA1 : CentredPastFlatLimitChartsStatement.{u} E :=
    centredPastFlatLimitCharts_of_children hDev (centredPastFlatChartsInjective_of_injOn hInjOn)
  exact centredSplitStaticEntropyLimit_closed_v2 centredChartKernelHarnack hA1
    (centredPolePastLaplacianBound_of_interior caloricLaplacianInteriorBound) hWeak

/-- **`hLim` at `n = 4` over the currently open leaves**, in the form consumed by
`Cor172ChainBootClosed.lean`. -/
theorem centredSplitStaticEntropyLimit_four_of_currentLeaves
    (hP161 : EpsRegCodimTwoDomainStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcpt : LimitRowSubseqSlabLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hclaim : CentredLimitCentreClaimStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hsplit : CentredLimitPastSplittingStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hric : CentredLimitPastRicciFlatStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcomp : CentredLimitFlatComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hwl : LimitRowWorldlineTransportStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcap : CentredLimitBallCaptureStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hWeak : LemWeakBckwdsPseudoStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hRig : PullbackCoincidenceRigidityStatement'.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_of_currentLeaves hP161 hcpt hclaim hsplit hric hcomp hwl hcap
    hWeak hRig

end RicciFlow.Bamler.Structure
