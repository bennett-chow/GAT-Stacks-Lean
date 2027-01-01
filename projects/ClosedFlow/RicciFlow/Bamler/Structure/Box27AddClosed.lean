/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27RowNashClosed
import RicciFlow.Bamler.Structure.Box27NashFinalGood
import RicciFlow.Bamler.Structure.Box27TangentCompactness
import RicciFlow.Bamler.Structure.Box27NashFatouRow
import RicciFlow.Bamler.Structure.Box27NashProofFloor

/-! # Bamler III, Addendum 2.7, over the null condition alone

`bamStruct_add_2_7_of_final_compact_null` (`Box27RowNashClosed.lean`) closes Addendum 2.7 over
the final intrinsic convergence (N1), the tangent compactness and the null condition at every
earlier time. (N1) is `box27FinalIntrinsic_of_children` over `box27NashLimitBounds`,
`box27NashFinalRowBounds` and `box27NashFinalGood`; the tangent compactness is
`box27TangentCompactness`. The null condition `Box210NullEveryStatement` is Lane C's.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **(N1): Theorem 2.10 at the final point, intrinsic form**, with no open children. -/
theorem box27FinalIntrinsic : Box27FinalIntrinsicStatement :=
  box27FinalIntrinsic_of_children box27NashLimitBounds box27NashFinalRowBounds box27NashFinalGood

/-- **Bamler III, Addendum 2.7**, over the null condition at every earlier time alone. -/
theorem bamStruct_add_2_7_of_null (hnull : Box210NullEveryStatement) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_final_compact_null box27FinalIntrinsic box27TangentCompactness hnull

end RicciFlow.Bamler.Structure
