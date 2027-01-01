/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralParity
import RicciFlow.GroupTheory.Quotient.CharacterLink

/-! # The actual parity-linked binary octahedral group -/

namespace BinaryOctahedral.ParityLink

/-- The actual fiber product inside the specified cyclic and quaternion factors. -/
abbrev Raw (m : ℕ) := CyclicCharacterLink.subgroup m BinaryOctahedral.parity

/-- The actual quotient by the intersection with the diagonal sign. -/
abbrev Effective (m : ℕ) := CyclicCharacterLink.Effective m BinaryOctahedral.parity
  ⟨centralSign, centralSign_mem_center⟩ centralSign_sq

/-- At odd half-order the actual effective group splits by central sign absorption. -/
def oddEquiv (m : ℕ) [NeZero m] (hm : Odd m) :
    Effective m ≃* Multiplicative (ZMod m) × Group :=
  CyclicCharacterLink.effectiveOddEquiv m hm BinaryOctahedral.parity
    ⟨centralSign, centralSign_mem_center⟩ centralSign_sq parity_centralSign

/-- The equivalence acts on raw representatives by the accepted explicit central map. -/
theorem oddEquiv_apply_mk (m : ℕ) [NeZero m] (hm : Odd m) (g : Raw m) :
    oddEquiv m hm (QuotientGroup.mk' (CyclicCharacterLink.centralKernel m BinaryOctahedral.parity
      ⟨centralSign, centralSign_mem_center⟩ centralSign_sq) g) =
      CentralCyclicQuotient.centralMap m hm centralSign centralSign_sq centralSign_commute g.val :=
  rfl

theorem raw_card (m : ℕ) [NeZero m] : Nat.card (Raw m) = 48 * m := by
  rw [CyclicCharacterLink.raw_card, Nat.card_eq_fintype_card (α := Group),
    BinaryOctahedral.card, Nat.mul_comm]

/-- The positive-parameter quotient order, including the change of kernel at even half-order. -/
theorem effective_card (m : ℕ) [NeZero m] :
    Nat.card (Effective m) = if Odd m then 48 * m else 24 * m := by
  by_cases hm : Odd m
  · rw [ite_eq_left hm]
    rw [CyclicCharacterLink.effective_card_odd m hm _ _ _ parity_centralSign,
      Nat.card_eq_fintype_card (α := Group), BinaryOctahedral.card, Nat.mul_comm]
  · rw [ite_eq_right hm]
    have he : Even m := Nat.not_odd_iff_even.mp hm
    rw [CyclicCharacterLink.effective_card_even m he _ _ _ parity_centralSign,
      Nat.card_eq_fintype_card (α := Group), BinaryOctahedral.card]
    omega

end BinaryOctahedral.ParityLink
