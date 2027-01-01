/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box211
import RicciFlow.Bamler.Structure.NashSupportRowIdentityBox210

/-! # Bamler III, Theorem 2.11: the row child discharged

With the row identity `box210RowNash`, box #4 is closed over four children: the intrinsic
convergence and the null condition of box #3, Lane C's transfer core, and the tangent-flow Nash
convergence.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Bamler III, Theorem 2.11**, over the four children left after `box210RowNash`. -/
theorem bamStruct_thm_2_11_of_four_children (hlim : Box210IntrinsicConvergenceStatement)
    (hnull : Box210NullEveryStatement) (htr : ∀ (n : ℕ) [NeZero n], RFLimitNashTransferStatement n)
    (htan : Box211TangentNashStatement) : BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_children box210RowNash hlim hnull htr htan

end RicciFlow.Bamler.Structure
