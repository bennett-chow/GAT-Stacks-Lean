/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210BoundsLimit
import RicciFlow.Bamler.Structure.Box210ChartVolume
import RicciFlow.Bamler.Structure.Box210RowFloor
import RicciFlow.Bamler.Structure.Box210BoundsIdent
import RicciFlow.Bamler.Structure.Box210Tight
import RicciFlow.Bamler.Structure.Box210Two
import RicciFlow.Bamler.Structure.Box211Four
import RicciFlow.Bamler.Structure.Box210RowPole

/-! # Theorem 15.45 (a) in the setting of Subsection 2.3: the proved children assembled

The chart volume density (`box210ChartVolume`) closes the chart piece, hence the good child
(`box210IntrinsicGood`) and the passage of the bounds to the limit (`box210BoundsLimit`). With the
proved tightness and row identity, the intrinsic convergence of Theorem 15.45 (a) rests only on the
approximating-pole child `Box210RowPoleStatement` (Bamler III, l.663–665),
proved as `box210RowPole`.
So Theorem 15.45 (a) holds unconditionally (`box210IntrinsicConvergence`), and Theorems 2.10 and
2.11 are restated over the children that remain.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- The good child of Theorem 15.45 (a) in the setting of Subsection 2.3, unconditionally. -/
theorem box210IntrinsicGood : Box210IntrinsicGoodStatement :=
  box210IntrinsicGood_of_chartPiece box210ChartPiece

/-- The passage of the bounds to the limit, unconditionally. -/
theorem box210BoundsLimit : Box210BoundsLimitStatement :=
  box210BoundsLimit_of_chartVolume box210ChartVolume

/-- The uniform bounds of Theorem 15.45 (a), over the approximating poles. -/
theorem box210IntrinsicBounds_of_rowPole (hpole : Box210RowPoleStatement) :
    Box210IntrinsicBoundsStatement :=
  box210IntrinsicBounds_of_children (box210BoundsRowFloor_of_children hpole)
    box210BoundsRowIdent box210BoundsLimit

/-- **Theorem 15.45 (a)** in the setting of Subsection 2.3, over the approximating poles. -/
theorem box210IntrinsicConvergence_of_rowPole (hpole : Box210RowPoleStatement) :
    Box210IntrinsicConvergenceStatement :=
  box210IntrinsicConvergence_of_children (box210IntrinsicBounds_of_rowPole hpole)
    box210IntrinsicTight box210IntrinsicGood

/-- **Bamler III, Theorem 2.10**, over the approximating poles and the null condition. -/
theorem bamStruct_thm_2_10_of_rowPole_null (hpole : Box210RowPoleStatement)
    (hnull : Box210NullEveryStatement) : BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_two_children (box210IntrinsicConvergence_of_rowPole hpole) hnull

/-- **Bamler III, Theorem 2.11**, over the approximating poles, the null condition, the Nash
transfer and the tangent-flow Nash child. -/
theorem bamStruct_thm_2_11_of_rowPole (hpole : Box210RowPoleStatement)
    (hnull : Box210NullEveryStatement) (htr : ∀ n [NeZero n], RFLimitNashTransferStatement n)
    (htan : Box211TangentNashStatement) : BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_four_children (box210IntrinsicConvergence_of_rowPole hpole) hnull htr htan

/-- **Theorem 15.45 (a)** in the setting of Subsection 2.3, unconditionally. -/
theorem box210IntrinsicConvergence : Box210IntrinsicConvergenceStatement :=
  box210IntrinsicConvergence_of_rowPole box210RowPole

/-- **Bamler III, Theorem 2.10**, over the null condition at every earlier time. -/
theorem bamStruct_thm_2_10_of_null (hnull : Box210NullEveryStatement) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_rowPole_null box210RowPole hnull

/-- **Bamler III, Theorem 2.11**, over the null condition, the Nash transfer and the tangent-flow
Nash child. -/
theorem bamStruct_thm_2_11_of_three_children (hnull : Box210NullEveryStatement)
    (htr : ∀ n [NeZero n], RFLimitNashTransferStatement n) (htan : Box211TangentNashStatement) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_rowPole box210RowPole hnull htr htan

end RicciFlow.Bamler.Structure
