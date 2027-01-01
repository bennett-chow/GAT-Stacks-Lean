/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.OrderCount
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilyCard

/-! # Exact element-order distribution in an actual linked tetrahedral quotient -/

namespace BinaryTetrahedral.TetrahedralLinkFamily

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
-- Fund finite kernel reduction of the explicit divisor searches and order multiset.
/-- Kernel-checked element orders in the actual canonical quotient, with identity excluded. -/
theorem element_orders_three :
    ((Finset.univ.erase 1 : Finset (Effective 3)).val.map
      FiniteGroup.computableOrder) =
      Multiset.replicate 1 2 + Multiset.replicate 2 3 + Multiset.replicate 6 4 +
      Multiset.replicate 2 6 + Multiset.replicate 6 9 + Multiset.replicate 12 12 +
      Multiset.replicate 6 18 + Multiset.replicate 72 27 + Multiset.replicate 36 36 +
      Multiset.replicate 72 54 := by
  unfold FiniteGroup.computableOrder
  simp only [show Fintype.card (Effective 3) = 216 by
    simpa only [Nat.card_eq_fintype_card] using effective_card 3]
  decide +kernel

end BinaryTetrahedral.TetrahedralLinkFamily
