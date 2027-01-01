/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27DiagonalRowNash
import RicciFlow.Bamler.Structure.Box27DiagonalNashLower

/-! # The diagonal of rescaled rows over the change-of-basepoints child

Assembly of `box27TangentDiagonalRows_of_children` (`Box27Diagonal.lean`) with the proved
row-Nash identity `box27DiagonalRowNash` and the lower bound
`box27DiagonalNashLower_of_children`: `Box27TangentDiagonalRowsStatement` rests on
`Box27DiagonalRowCloseStatement` (Bamler II, change of basepoints at a fixed scale) and the
box #3 children `Box210IntrinsicConvergenceStatement`, `Box210NullEveryStatement`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **The diagonal of rescaled rows** (`Box27TangentDiagonalRowsStatement`), over the
change-of-basepoints child and the box #3 children. -/
theorem box27TangentDiagonalRows_of_close (hclose : Box27DiagonalRowCloseStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement) :
    Box27TangentDiagonalRowsStatement :=
  box27TangentDiagonalRows_of_children hclose box27DiagonalRowNash
    (box27DiagonalNashLower_of_children hlim hnull)

end RicciFlow.Bamler.Structure
