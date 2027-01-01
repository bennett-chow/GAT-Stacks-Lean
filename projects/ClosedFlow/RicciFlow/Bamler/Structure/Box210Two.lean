/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Setting
import RicciFlow.Bamler.Structure.NashSupportRowIdentityBox210

/-! # Bamler III, Theorem 2.10: setting and row children discharged

With Lane C's setting adapter `box210Setting` and the row identity `box210RowNash`, box #3 is
closed over the two remaining children: the intrinsic convergence (Theorem 15.45(a) in the
setting of Subsection 2.3) and the null condition at every earlier time.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Bamler III, Theorem 2.10**, over the intrinsic convergence and the null condition. -/
theorem bamStruct_thm_2_10_of_two_children (hlim : Box210IntrinsicConvergenceStatement)
    (hnull : Box210NullEveryStatement) : BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_three_children box210RowNash hlim hnull

end RicciFlow.Bamler.Structure
