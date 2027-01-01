/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Finite
import RicciFlow.GroupTheory.Quaternion.ParityLinkCard

/-! # Exact cyclic subgroup enumerations of linked effective quotients -/

namespace FiniteCyclicSubgroups

open QuaternionGroup.ParityLink

set_option maxRecDepth 8192 in
/-- The eight distinct nontrivial cyclic subgroups of the effective C8–Q12 link. -/
theorem cyclic_orders_parity_two_three :
    (cyclicCarriers (Effective 2 3)).val.map Finset.card =
      {2, 3, 4, 6, 8, 8, 8, 12} := by decide +kernel

set_option maxRecDepth 8192 in
/-- The ten distinct nontrivial cyclic subgroups of the effective C8–Q20 link. -/
theorem cyclic_orders_parity_two_five :
    (cyclicCarriers (Effective 2 5)).val.map Finset.card =
      {2, 4, 5, 8, 8, 8, 8, 8, 10, 20} := by decide +kernel

end FiniteCyclicSubgroups
