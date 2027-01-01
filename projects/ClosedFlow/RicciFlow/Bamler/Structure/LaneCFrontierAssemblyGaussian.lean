/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LaneCFrontierAssembly
import RicciFlow.Bamler.Structure.LimitNashCenterBallGaussianNull
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquationAssembly

/-! # Lane C frontier assemblies with the Gaussian core discharged (add-only siblings)

The chart-kernel Gaussian core is proved outright (`chartBlowupRescaledJetBound`,
`chartBlowupRescaledEquation`, `chartKernelGaussianAsymptotics`, in
`ChartBlowupRescaledEquationAssembly.lean`). These siblings of the assemblies in
`LaneCFrontierAssembly.lean`, `RFLimitNashTransferAt.lean` and
`LimitNashCenterBallGaussianNull.lean` drop the `hJet`, `hEq` and `hK` hypotheses. Every remaining
hypothesis is a still-open frontier leaf (or, for the Nash transfer and the centre-ball
Gaussian, the box-level null condition), unchanged from the originals.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **The Nash-entropy transfer over the null condition alone** (Gaussian core proved). -/
theorem rfLimitNashTransfer_of_null (hnull : Box210NullEveryStatement) :
    ∀ n [NeZero n], RFLimitNashTransferStatement n :=
  rfLimitNashTransfer_of_null_gaussian hnull chartKernelGaussianAsymptotics

/-- **The per-limit small-scale Nash entropy, proved outright.** -/
theorem limitNashSmallScaleRegularAt (n : ℕ) [NeZero n] :
    LimitNashSmallScaleRegularAtStatement n :=
  limitNashSmallScaleRegularAt_of_gaussian chartKernelGaussianAsymptotics n

/-- **The unprimed centre-ball Gaussian over the null condition alone.** -/
theorem limitNashCenterBallGaussian_of_null (hnull : Box210NullEveryStatement) (n : ℕ)
    [NeZero n] : LimitNashCenterBallGaussianStatement n :=
  limitNashCenterBallGaussian_of_null_gaussian hnull chartKernelGaussianAsymptotics n

/-- **NullEvery over the frontier, Gaussian core discharged.** -/
theorem box210NullEvery_of_frontier'
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) : Box210NullEveryStatement :=
  box210NullEvery_of_frontier chartBlowupRescaledJetBound chartBlowupRescaledEquation hcorr hBoot
    hFlatG hConeLimG hLim hCharts hOther

/-- **Box #3, Bamler III Theorem 2.10, over the frontier, Gaussian core discharged.** -/
theorem bamStruct_thm_2_10_of_frontier'
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_frontier chartBlowupRescaledJetBound chartBlowupRescaledEquation hcorr
    hBoot hFlatG hConeLimG hLim hCharts hOther

/-- **Box #6, Bamler III Theorem 2.5, over the frontier, Gaussian core discharged.** -/
theorem bamStruct_thm_2_5_of_frontier'
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement)
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_frontier chartBlowupRescaledJetBound chartBlowupRescaledEquation hcorr
    hBoot hFlatG hConeLimG hLim hCharts hOther

end RicciFlow.Bamler.Structure
