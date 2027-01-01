/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27Closed
import RicciFlow.Bamler.Structure.Box211NashBased

/-! # Box #4: the based-Nash identity discharged

The based-Nash identity (`box211LimitNashBased`) is proved, so Bamler III, Theorem 2.11 rests on
the null condition, the Nash transfer and the row Nash convergence of Addendum 2.7.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Bamler III, Theorem 2.11**, over the null condition, the Nash transfer and the row Nash
convergence of box #2. -/
theorem bamStruct_thm_2_11_of_null_transfer_rowNash (hnull : Box210NullEveryStatement)
    (htr : ∀ n [NeZero n], RFLimitNashTransferStatement n) (hrow : Box27RowNashStatement) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_remaining hnull htr hrow box211LimitNashBased

end RicciFlow.Bamler.Structure
