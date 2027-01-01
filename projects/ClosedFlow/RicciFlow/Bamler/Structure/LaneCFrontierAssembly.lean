/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmProved
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSingularCover
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitStarCover
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowMass
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowNash
import RicciFlow.Bamler.Structure.Box210NullEvery
import RicciFlow.Bamler.Structure.Box210Closed
import RicciFlow.Bamler.Structure.RFLimitNashTransferAt
import RicciFlow.Bamler.Structure.BoxThm25
import RicciFlow.Bamler.Structure.ChartBlowupRescaledControlSmooth
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverseProof
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverse
import RicciFlow.Bamler.Structure.SmallBallGaussianVolume
import RicciFlow.Bamler.Structure.MetricFlowRescaleFutureContinuous
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftLimit
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTransfer
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTdrrm
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitOpenTruncRadius
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleTruncationTransfer
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleDataProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRoomPoleData
import RicciFlow.Bamler.Structure.BasicCoveringRecentre
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitDisjointPackingProof
import RicciFlow.Bamler.Structure.Prop171TransportProof
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof
import RicciFlow.Bamler.Structure.NashSupportRowIdentityBox210

/-! # Lane C: the NullEvery assembly and boxes #3, #6 and #8 over the current open frontier

Bamler III, arXiv:2009.03243v2. Each theorem here only composes proved reductions; it adds no
mathematical content and no new open child. The hypotheses are the current open leaves:

* the Gaussian core: `ChartBlowupRescaledJetBoundStatement.{0}` and
  `ChartBlowupRescaledEquationStatement.{0}`;
* the pole cover: `NoncollapsedRFLimitShiftCorrespondenceStatement`;
* six of Lane A's eight Cor 17.2 frontier children. The other two are proved and plugged in:
  `hTransport := prop171CanonicalTransport 4` and `hDegG := codimTwoHalfSpaceDegreeGen 4`.

## Non-circularity

No binder of any theorem here, nor of any reduction it calls, is `Box210NullEveryStatement`,
a `StarCover` or `SubseqSmoothSubset` statement, a box statement, `RFLimitNashTransferStatement`,
a radius transfer, or a non-`At` Nash statement; those appear only as assembled conclusions.
The NullEvery chain uses only `limitNashSmallScaleRegularAt_of_gaussian`, which takes `hK`
alone. `rfLimitNashTransfer_of_null_gaussian` (which consumes NullEvery) is used only for box #6,
downstream of the assembled NullEvery. -/

namespace RicciFlow.Bamler.Structure

/-- The chart-kernel Gaussian asymptotics over the jet-bound and equation leaves. -/
theorem laneCFrontierChartKernelGaussian (hJet : ChartBlowupRescaledJetBoundStatement.{0})
    (hEq : ChartBlowupRescaledEquationStatement.{0}) : ChartKernelGaussianAsymptoticsStatement :=
  chartKernelGaussianAsymptoticsStatement_of_U
    (chartKernelGaussianAsymptoticsU_of_children
      (chartKernelPointwiseGaussianU_of_jetBound_equation hJet hEq) smallBallGaussianVolumeU)

/-- The per-limit small-scale Nash entropy (the `At` version only) over the Gaussian core. -/
theorem laneCFrontierSmallScaleAt (hJet : ChartBlowupRescaledJetBoundStatement.{0})
    (hEq : ChartBlowupRescaledEquationStatement.{0}) (n : ℕ) [NeZero n] :
    LimitNashSmallScaleRegularAtStatement n :=
  limitNashSmallScaleRegularAt_of_gaussian (laneCFrontierChartKernelGaussian hJet hEq) n

/-- The room-pole cover over the shift correspondence leaf. -/
theorem laneCFrontierRoomPoleCover (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement) :
    NoncollapsedRFLimitRoomPoleCoverStatement :=
  noncollapsedRFLimitRoomPoleCover_of_plain noncollapsedRFLimitBasicCovering
    (noncollapsedRFLimitRoomPolePlainCover_of_poleData
      (noncollapsedRFLimitPoleData_of_children noncollapsedRFLimitPoleTruncation
        (noncollapsedRFLimitTruncTdrrm_of_children
          (noncollapsedRFLimitShiftTransfer_of_child
            (noncollapsedRFLimitShiftLimit_of_children metricFlowRescaleFutureContinuous hcorr))
          noncollapsedRFLimitOpenTruncRadius)))

/-- The uniform subsequence cover of `𝒮*(κ)` over the shift correspondence and the six open
Cor 17.2 frontier children. -/
theorem laneCFrontierSubseqStarCoverUnif
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    NoncollapsedRFLimitSubseqStarCoverUnifStatement :=
  noncollapsedRFLimitSubseqStarCoverUnif_of_roomPole_frontier (laneCFrontierRoomPoleCover hcorr)
    (prop171CanonicalTransport 4) hBoot hFlatG hConeLimG
    (codimTwoHalfSpaceDegreeGen (E := EuclideanSpace ℝ (Fin 4)) 4) hLim hCharts hOther

/-- The cover of `𝒮*` over the frontier (StarCover from SubseqStarCover and SubseqSmoothSubset,
the latter through the per-limit small-scale Nash entropy of
`limitNashSmallScaleRegularAt_of_gaussian`). -/
theorem laneCFrontierStarCover (hJet : ChartBlowupRescaledJetBoundStatement.{0})
    (hEq : ChartBlowupRescaledEquationStatement.{0})
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    NoncollapsedRFLimitStarCoverStatement :=
  noncollapsedRFLimitStarCover_of_children
    (noncollapsedRFLimitSubseqStarCover_of_unif
      (laneCFrontierSubseqStarCoverUnif hcorr hBoot hFlatG hConeLimG hLim hCharts hOther))
    (noncollapsedRFLimitSubseqSmoothSubset_of_perLimit
      (laneCFrontierSubseqStarCoverUnif hcorr hBoot hFlatG hConeLimG hLim hCharts hOther)
      (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash) box210RowNash
      box210IntrinsicConvergence (laneCFrontierSmallScaleAt hJet hEq))

/-- **`ν_{x;s}(𝒮*_s) = 0` (`Box210NullEveryStatement`) over the current open frontier.** -/
theorem box210NullEvery_of_frontier (hJet : ChartBlowupRescaledJetBoundStatement.{0})
    (hEq : ChartBlowupRescaledEquationStatement.{0})
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) : Box210NullEveryStatement :=
  box210NullEvery_of_children (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash)
    (laneCFrontierStarCover hJet hEq hcorr hBoot hFlatG hConeLimG hLim hCharts hOther)

/-- **Box #3, Bamler III Theorem 2.10, over the current open frontier.** -/
theorem bamStruct_thm_2_10_of_frontier (hJet : ChartBlowupRescaledJetBoundStatement.{0})
    (hEq : ChartBlowupRescaledEquationStatement.{0})
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_null
    (box210NullEvery_of_frontier hJet hEq hcorr hBoot hFlatG hConeLimG hLim hCharts hOther)

/-- **Box #8, Bamler III Theorem 2.4(b), over the current open frontier.** The Gaussian core is
not needed: the singular cover comes from the uniform subsequence cover. -/
theorem bamStruct_thm_2_4b_of_frontier
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_children (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash)
    (noncollapsedRFLimitSingularCover_of_subseqStarCoverUnif
      (laneCFrontierSubseqStarCoverUnif hcorr hBoot hFlatG hConeLimG hLim hCharts hOther))

/-- **Box #6, Bamler III Theorem 2.5 (`ℛ ⊆ ℛ*`), over the current open frontier.** The Nash
transfer is an intermediate here, assembled from the NullEvery assembly and the Gaussian core. -/
theorem bamStruct_thm_2_5_of_frontier (hJet : ChartBlowupRescaledJetBoundStatement.{0})
    (hEq : ChartBlowupRescaledEquationStatement.{0})
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_nashTransfer
    (rfLimitNashTransfer_of_null_gaussian
      (box210NullEvery_of_frontier hJet hEq hcorr hBoot hFlatG hConeLimG hLim hCharts hOther)
      (laneCFrontierChartKernelGaussian hJet hEq))

end RicciFlow.Bamler.Structure
