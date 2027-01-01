/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Finite
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkCard

/-! # Distinct cyclic subgroups of the effective C18–T* linked action -/

namespace FiniteCyclicSubgroups

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction enumerates powers and compares carriers in the 72-element quotient.
/-- The seventeen distinct nontrivial cyclic subgroups of the actual canonical
quotient, enumerated by powers and compared as finite subsets. -/
theorem cyclic_orders_tetrahedral_linked :
    (cyclicCarriers BinaryTetrahedral.TetrahedralLink.Effective).val.map Finset.card =
      {2, 3, 4, 4, 4, 6, 9, 9, 9, 9, 12, 12, 12, 18, 18, 18, 18} := by
  decide +kernel

end FiniteCyclicSubgroups
