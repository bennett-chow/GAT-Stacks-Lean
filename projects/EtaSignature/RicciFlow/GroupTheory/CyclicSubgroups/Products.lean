/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Bounded
import RicciFlow.GroupTheory.CyclicSubgroups.Examples
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedral

/-! # Distinct cyclic subgroups of circle products with quaternion groups -/

namespace FiniteCyclicSubgroups

/-- A right-factor order bound shortens canonical enumeration for a cyclic product. -/
theorem cyclicCarriers_cyclic_prod_eq_image_range (m : ℕ) [NeZero m]
    (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (b : ℕ) (hb : ∀ g : G, orderOf g ≤ b) :
    cyclicCarriers (Multiplicative (ZMod m) × G) = (Finset.univ.erase 1).image
      (fun g : Multiplicative (ZMod m) × G =>
        (Finset.range (m * b)).image (fun k => g ^ k)) := by
  apply cyclicCarriers_eq_image_range
  intro g
  rw [Prod.orderOf]
  have hg : orderOf g.1 ≤ m := by simpa using (orderOf_le_card_univ (x := g.1))
  exact (Nat.lcm_le_mul (orderOf_pos g.1) (orderOf_pos g.2)).trans (Nat.mul_le_mul hg (hb g.2))

private theorem quaternion_two_order_bound (g : QuaternionGroup 2) : orderOf g ≤ 4 :=
  orderOf_le_of_pow_eq_one (by decide) (by revert g; decide +kernel)

private theorem quaternion_three_order_bound (g : QuaternionGroup 3) : orderOf g ≤ 6 := by
  have h : ∀ g : QuaternionGroup 3, g ^ 4 = 1 ∨ g ^ 6 = 1 := by decide +kernel
  rcases h g with h | h
  · exact (orderOf_le_of_pow_eq_one (by decide) h).trans (by decide)
  · exact orderOf_le_of_pow_eq_one (by decide) h

set_option maxRecDepth 8192 in
private theorem tetrahedral_order_bound (g : BinaryTetrahedral.Group) : orderOf g ≤ 6 := by
  have h : ∀ g : BinaryTetrahedral.Group, g ^ 4 = 1 ∨ g ^ 6 = 1 := by decide +kernel
  rcases h g with h | h
  · exact (orderOf_le_of_pow_eq_one (by decide) h).trans (by decide)
  · exact orderOf_le_of_pow_eq_one (by decide) h

/-- Canonical carrier enumeration for the circle times Q8 uses at most `4m` powers. -/
theorem cyclicCarriers_cyclic_quaternion_two (m : ℕ) [NeZero m] :
    cyclicCarriers (Multiplicative (ZMod m) × QuaternionGroup 2) =
      (Finset.univ.erase 1).image (fun g : Multiplicative (ZMod m) × QuaternionGroup 2 =>
        (Finset.range (m * 4)).image (fun k => g ^ k)) :=
  cyclicCarriers_cyclic_prod_eq_image_range m _ 4 quaternion_two_order_bound

/-- Canonical carrier enumeration for the circle times Q12 uses at most `6m` powers. -/
theorem cyclicCarriers_cyclic_quaternion_three (m : ℕ) [NeZero m] :
    cyclicCarriers (Multiplicative (ZMod m) × QuaternionGroup 3) =
      (Finset.univ.erase 1).image (fun g : Multiplicative (ZMod m) × QuaternionGroup 3 =>
        (Finset.range (m * 6)).image (fun k => g ^ k)) :=
  cyclicCarriers_cyclic_prod_eq_image_range m _ 6 quaternion_three_order_bound

/-- Canonical carrier enumeration for a circle times Hurwitz units uses `6m` powers. -/
theorem cyclicCarriers_cyclic_binaryTetrahedral (m : ℕ) [NeZero m] :
    cyclicCarriers (Multiplicative (ZMod m) × BinaryTetrahedral.Group) =
      (Finset.univ.erase 1).image
        (fun g : Multiplicative (ZMod m) × BinaryTetrahedral.Group =>
          (Finset.range (m * 6)).image (fun k => g ^ k)) :=
  cyclicCarriers_cyclic_prod_eq_image_range m _ 6 tetrahedral_order_bound

set_option maxRecDepth 8192 in
/-- Exact multiset of distinct nontrivial cyclic-subgroup orders for this mixed group. -/
theorem cyclic_orders_three_quaternion_two :
    (cyclicCarriers (Multiplicative (ZMod 3) × QuaternionGroup 2)).val.map Finset.card =
      (([2, 3, 4, 4, 4, 6, 12, 12, 12] : List ℕ) : Multiset ℕ) := by
  rw [cyclicCarriers_cyclic_quaternion_two]
  decide +kernel

/-- The number of distinct nontrivial cyclic subgroups in this mixed group. -/
theorem cyclic_card_three_quaternion_two :
    (cyclicCarriers (Multiplicative (ZMod 3) × QuaternionGroup 2)).card = 9 := by
  simpa using congrArg Multiset.card cyclic_orders_three_quaternion_two

set_option maxRecDepth 8192 in
/-- Exact multiset of distinct nontrivial cyclic-subgroup orders for this mixed group. -/
theorem cyclic_orders_five_quaternion_two :
    (cyclicCarriers (Multiplicative (ZMod 5) × QuaternionGroup 2)).val.map Finset.card =
      (([2, 4, 4, 4, 5, 10, 20, 20, 20] : List ℕ) : Multiset ℕ) := by
  rw [cyclicCarriers_cyclic_quaternion_two]
  decide +kernel

/-- The number of distinct nontrivial cyclic subgroups in this mixed group. -/
theorem cyclic_card_five_quaternion_two :
    (cyclicCarriers (Multiplicative (ZMod 5) × QuaternionGroup 2)).card = 9 := by
  simpa using congrArg Multiset.card cyclic_orders_five_quaternion_two

set_option maxRecDepth 8192 in
/-- Exact multiset of distinct nontrivial cyclic-subgroup orders for this mixed group. -/
theorem cyclic_orders_five_quaternion_three :
    (cyclicCarriers (Multiplicative (ZMod 5) × QuaternionGroup 3)).val.map Finset.card =
      (([2, 3, 4, 4, 4, 5, 6, 10, 15, 20, 20, 20, 30] : List ℕ) : Multiset ℕ) := by
  rw [cyclicCarriers_cyclic_quaternion_three]
  decide +kernel

/-- The number of distinct nontrivial cyclic subgroups in this mixed group. -/
theorem cyclic_card_five_quaternion_three :
    (cyclicCarriers (Multiplicative (ZMod 5) × QuaternionGroup 3)).card = 13 := by
  simpa using congrArg Multiset.card cyclic_orders_five_quaternion_three

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks all 120 actual elements and their bounded cyclic carriers.
/-- Exact multiset of distinct nontrivial cyclic-subgroup orders for this mixed group. -/
theorem cyclic_orders_five_binaryTetrahedral :
    (cyclicCarriers (Multiplicative (ZMod 5) × BinaryTetrahedral.Group)).val.map Finset.card =
      (([2, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 10, 15, 15, 15, 15, 20,
        20, 20, 30, 30, 30, 30] : List ℕ) : Multiset ℕ) := by
  rw [cyclicCarriers_cyclic_binaryTetrahedral]
  decide +kernel

/-- The number of distinct nontrivial cyclic subgroups in this mixed group. -/
theorem cyclic_card_five_binaryTetrahedral :
    (cyclicCarriers (Multiplicative (ZMod 5) × BinaryTetrahedral.Group)).card = 25 := by
  simpa using congrArg Multiset.card cyclic_orders_five_binaryTetrahedral

end FiniteCyclicSubgroups
