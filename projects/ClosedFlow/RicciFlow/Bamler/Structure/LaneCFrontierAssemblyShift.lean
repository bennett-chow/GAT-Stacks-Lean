/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LaneCFrontierAssemblyGaussian
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrTransfer

/-! # Lane C frontier assemblies with the Gaussian core and the shift correspondence discharged

Add-only siblings of `LaneCFrontierAssembly.lean` and `LaneCFrontierAssemblyGaussian.lean`.
The Gaussian core (`chartBlowupRescaledJetBound`, `chartBlowupRescaledEquation`) and the shift
correspondence (`noncollapsedRFLimitShiftCorrespondence`) are proved outright, so the remaining
hypotheses are the six still-open leaves `hBoot`, `hFlatG`, `hConeLimG`, `hLim`, `hCharts`,
`hOther`, unchanged from the originals.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **The room-pole cover, proved outright.** -/
theorem noncollapsedRFLimitRoomPoleCover : NoncollapsedRFLimitRoomPoleCoverStatement :=
  laneCFrontierRoomPoleCover noncollapsedRFLimitShiftCorrespondence

/-- **NullEvery over the six open leaves.** -/
theorem box210NullEvery_of_leaves
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) : Box210NullEveryStatement :=
  box210NullEvery_of_frontier' noncollapsedRFLimitShiftCorrespondence hBoot hFlatG hConeLimG hLim
    hCharts hOther

/-- **Box #3, Bamler III Theorem 2.10, over the six open leaves.** -/
theorem bamStruct_thm_2_10_of_leaves
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_frontier' noncollapsedRFLimitShiftCorrespondence hBoot hFlatG hConeLimG
    hLim hCharts hOther

/-- **Box #6, Bamler III Theorem 2.5, over the six open leaves.** -/
theorem bamStruct_thm_2_5_of_leaves
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_frontier' noncollapsedRFLimitShiftCorrespondence hBoot hFlatG hConeLimG
    hLim hCharts hOther

/-- **Box #8, Bamler III Theorem 2.4(b), over the six open leaves.** -/
theorem bamStruct_thm_2_4b_of_leaves
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_frontier noncollapsedRFLimitShiftCorrespondence hBoot hFlatG hConeLimG
    hLim hCharts hOther

end RicciFlow.Bamler.Structure
