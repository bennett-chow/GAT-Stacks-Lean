/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashRowGood
import RicciFlow.Bamler.Structure.Box27NashFatouRow
import RicciFlow.Bamler.Structure.Box27NashProofRowBounds
import RicciFlow.Bamler.Structure.Box211Closed

/-! # Box #2's row Nash convergence, unconditionally; Theorem 2.11 over two children

The limit bounds (`box27NashLimitBounds`), the row bounds (`box27NashRowBounds`) and the good sets
(`box27NashRowGood`) are proved, so the row Nash convergence of Addendum 2.7 holds
(`box27RowNash`). Bamler III, Theorem 2.11 then rests on the null condition and the Nash transfer;
Addendum 2.7 on its final intrinsic convergence, the tangent compactness and the null condition.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **The row Nash convergence of Addendum 2.7**, unconditionally. -/
theorem box27RowNash : Box27RowNashStatement :=
  box27RowNash_of_children box27NashLimitBounds box27NashRowBounds box27NashRowGood

/-- **Bamler III, Theorem 2.11**, over the null condition and the Nash transfer. -/
theorem bamStruct_thm_2_11_of_null_transfer (hnull : Box210NullEveryStatement)
    (htr : ∀ n [NeZero n], RFLimitNashTransferStatement n) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_null_transfer_rowNash hnull htr box27RowNash

/-- **Bamler III, Addendum 2.7**, over the final intrinsic convergence, the tangent compactness
and the null condition. -/
theorem bamStruct_add_2_7_of_final_compact_null (hfin : Box27FinalIntrinsicStatement)
    (hcpt : Box27TangentCompactnessStatement) (hnull : Box210NullEveryStatement) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_remaining hfin box27RowNash hcpt hnull

end RicciFlow.Bamler.Structure
