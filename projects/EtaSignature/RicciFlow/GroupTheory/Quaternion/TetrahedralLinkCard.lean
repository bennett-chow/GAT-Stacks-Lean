/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLink
import Mathlib.GroupTheory.Index

/-! # Cardinalities of the cubic-linked effective tetrahedral quotient -/

namespace BinaryTetrahedral.TetrahedralLink

/-- The actual cubic fiber product has 144 elements. -/
theorem raw_card : Nat.card subgroup = 144 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The specified diagonal subgroup has exactly two elements. -/
theorem centralKernel_card : Nat.card centralKernel = 2 := by
  change ({(1 : subgroup), diagonal} : Set subgroup).ncard = 2
  exact Set.ncard_pair diagonal_ne_one.symm

/-- The actual effective quotient has 72 elements. -/
theorem effective_card : Nat.card Effective = 72 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup centralKernel
  rw [raw_card, centralKernel_card] at h
  change 144 = Nat.card Effective * 2 at h
  omega

end BinaryTetrahedral.TetrahedralLink
