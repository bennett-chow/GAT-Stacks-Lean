/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedral
import RicciFlow.GroupTheory.CyclicSubgroups.Finite

/-! # Distinct cyclic subgroups of the Hurwitz-unit model -/

namespace BinaryTetrahedral

open FiniteCyclicSubgroups

set_option maxRecDepth 8192 in
/-- There are twelve distinct nontrivial cyclic subgroups. -/
theorem cyclic_carrier_card : (cyclicCarriers Group).card = 12 := by decide +kernel

set_option maxRecDepth 8192 in
/-- The cyclic carrier orders, with multiplicities, are C2, four C3, three C4, four C6. -/
theorem cyclic_carrier_orders :
    (cyclicCarriers Group).val.map Finset.card =
      (([2, 3, 3, 3, 3, 4, 4, 4, 6, 6, 6, 6] : List ℕ) : Multiset ℕ) := by decide +kernel

open scoped Quaternion in
/-- Independent rational Cayley sum over the actual quaternion coordinates.
The identity contributes zero under field division, so no erased sum is needed. -/
theorem cayley_sum :
    (∑ g : Group, (1 + (g.val : ℍ[ℚ]).re) / (1 - (g.val : ℍ[ℚ]).re)) =
      (98 / 3 : ℚ) := by decide +kernel

end BinaryTetrahedral
