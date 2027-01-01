/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryIcosahedral
import RicciFlow.GroupTheory.CyclicSubgroups.Bounded
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # Distinct cyclic subgroups of the exact quaternion model -/

namespace BinaryIcosahedral

open FiniteCyclicSubgroups

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction verifies the period disjunction on all 120 exact quaternions.
private theorem order_bound (g : Group) : orderOf g ≤ 10 := by
  have h : ∀ g : Group, g ^ 4 = 1 ∨ g ^ 6 = 1 ∨ g ^ 10 = 1 := by decide +kernel
  rcases h g with h | h | h
  · exact (orderOf_le_of_pow_eq_one (by decide) h).trans (by decide)
  · exact (orderOf_le_of_pow_eq_one (by decide) h).trans (by decide)
  · exact orderOf_le_of_pow_eq_one (by decide) h

/-- The canonical cyclic carriers can be computed using only the first 10 powers. -/
theorem cyclic_carriers_eq :
    cyclicCarriers Group = (Finset.univ.erase 1).image
      (fun g : Group => (Finset.range 10).image (fun n => g ^ n)) :=
  cyclicCarriers_eq_image_range 10 order_bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- Kernel reduction checks every exact finite carrier and its multiplicity.
/-- The exact multiset of orders of all distinct nontrivial cyclic subgroups. -/
theorem cyclic_carrier_orders :
    (cyclicCarriers Group).val.map Finset.card =
      (([2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4,
        4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
        4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6,
        6, 6, 6, 6, 6, 6, 10, 10, 10, 10, 10, 10] : List ℕ) : Multiset ℕ) := by
  rw [cyclic_carriers_eq]
  decide +kernel

/-- There are 48 distinct nontrivial cyclic subgroups. -/
theorem cyclic_carrier_card : (cyclicCarriers Group).card = 48 := by
  simpa using congrArg Multiset.card cyclic_carrier_orders

end BinaryIcosahedral
