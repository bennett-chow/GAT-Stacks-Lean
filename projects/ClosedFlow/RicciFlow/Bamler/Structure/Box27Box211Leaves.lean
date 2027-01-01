/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27AddClosed
import RicciFlow.Bamler.Structure.Box211NullClosed
import RicciFlow.Bamler.Structure.LaneCFrontierAssemblyShift

/-! # Boxes #2 and #4 over the six Corollary 17.2 leaves

Lane C's `box210NullEvery_of_leaves` (`LaneCFrontierAssemblyShift.lean`) discharges the null
condition at every earlier time over the same six leaves as box #3. Composed with
`bamStruct_add_2_7_of_null` (`Box27AddClosed.lean`) and `bamStruct_thm_2_11_of_null`
(`Box211NullClosed.lean`), Addendum 2.7 and Theorem 2.11 rest on exactly those leaves.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Box #2, Bamler III Addendum 2.7, over the six open leaves.** -/
theorem bamStruct_add_2_7_of_leaves
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_null
    (box210NullEvery_of_leaves hBoot hFlatG hConeLimG hLim hCharts hOther)

/-- **Box #4, Bamler III Theorem 2.11, over the six open leaves.** -/
theorem bamStruct_thm_2_11_of_leaves
    (hBoot : ConeChartsOfWorkingAssumptionThreeStatement.{0})
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCharts : TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hOther : Prop171OtherDimensionsStatement.{0}) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_null
    (box210NullEvery_of_leaves hBoot hFlatG hConeLimG hLim hCharts hOther)

end RicciFlow.Bamler.Structure
