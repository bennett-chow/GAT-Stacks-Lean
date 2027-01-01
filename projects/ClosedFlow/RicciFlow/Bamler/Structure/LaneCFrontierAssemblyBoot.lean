/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LaneCFrontierAssemblyShift
import RicciFlow.Bamler.Structure.ConeChartsBootstrapClosed
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGenClosed

/-! # Lane C frontier assemblies with `hBoot` and `hFlatG` discharged

Add-only siblings of `LaneCFrontierAssemblyShift.lean`. The bootstrap `hBoot` is B's
`coneChartsOfWorkingAssumptionThree_closed₀` and the flat-limit scalar `hFlatG` is B's
`codimTwoFlatLimitScalarGen` (Theorem 9.31 along the rows). The remaining hypotheses are the
four still-open leaves `hConeLimG`, `hLim`, `hCharts`, `hOther`, unchanged from the originals.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **NullEvery over the four open leaves.** -/
theorem box210NullEvery_of_fourLeaves
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) : Box210NullEveryStatement :=
  box210NullEvery_of_leaves coneChartsOfWorkingAssumptionThree_closed₀
    (codimTwoFlatLimitScalarGen (by norm_num)) hConeLimG hLim hCharts hOther

/-- **Box #3, Bamler III Theorem 2.10, over the four open leaves.** -/
theorem bamStruct_thm_2_10_of_fourLeaves
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_leaves coneChartsOfWorkingAssumptionThree_closed₀
    (codimTwoFlatLimitScalarGen (by norm_num)) hConeLimG hLim hCharts hOther

/-- **Box #6, Bamler III Theorem 2.5, over the four open leaves.** -/
theorem bamStruct_thm_2_5_of_fourLeaves
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_leaves coneChartsOfWorkingAssumptionThree_closed₀
    (codimTwoFlatLimitScalarGen (by norm_num)) hConeLimG hLim hCharts hOther

/-- **Box #8, Bamler III Theorem 2.4(b), over the four open leaves.** -/
theorem bamStruct_thm_2_4b_of_fourLeaves
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_leaves coneChartsOfWorkingAssumptionThree_closed₀
    (codimTwoFlatLimitScalarGen (by norm_num)) hConeLimG hLim hCharts hOther

end RicciFlow.Bamler.Structure
