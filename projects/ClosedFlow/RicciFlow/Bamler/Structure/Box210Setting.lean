/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting

/-! # Bamler III, Theorem 2.10: the setting child discharged

Lane C's adapter `box210Setting` (`NoncollapsedRFLimitSetting.lean`) proves the setting child
`Box210SettingStatement` of `bamStruct_thm_2_10_of_children` (`Box210.lean`). The box is then
closed over the three remaining children: the row Nash identity, the intrinsic convergence
(Theorem 15.45(a) in the setting of Subsection 2.3) and the null condition at every earlier time.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Bamler III, Theorem 2.10**, over the three children left after the setting adapter. -/
theorem bamStruct_thm_2_10_of_three_children (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_children box210Setting hrow hlim hnull

end RicciFlow.Bamler.Structure
