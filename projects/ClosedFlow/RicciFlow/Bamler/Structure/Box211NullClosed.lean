/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27RowNashClosed
import RicciFlow.Bamler.Structure.LaneCFrontierAssemblyGaussian

/-! # Bamler III, Theorem 2.11 over the null condition alone

Lane C's `rfLimitNashTransfer_of_null` (`LaneCFrontierAssemblyGaussian.lean`) discharges the
Nash transfer child of `bamStruct_thm_2_11_of_null_transfer` (`Box27RowNashClosed.lean`), so
box #4 rests exactly where box #2 does: on `Box210NullEveryStatement`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Bamler III, Theorem 2.11**, over the null condition at every earlier time alone. -/
theorem bamStruct_thm_2_11_of_null (hnull : Box210NullEveryStatement) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_null_transfer hnull (rfLimitNashTransfer_of_null hnull)

end RicciFlow.Bamler.Structure
