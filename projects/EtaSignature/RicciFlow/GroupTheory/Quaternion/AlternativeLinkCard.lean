/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.AlternativeLink

/-! # Orders of alternative quaternion links and their effective quotients -/

namespace QuaternionGroup.AlternativeLink

/-- The raw link has index two in the specified direct product. -/
theorem raw_card (m n : ℕ) [NeZero m] [NeZero n] (hn : Even n) (ε : ZMod 2) :
    Nat.card (Raw m n hn ε) = 4 * m * n := by
  rw [CyclicCharacterLink.raw_card, Nat.card_eq_fintype_card (α := QuaternionGroup n), card]
  ring

/-- The actual diagonal intersection is trivial for every odd left parameter. -/
theorem centralKernel_eq_bot_odd (m n : ℕ) (hm : Odd m) (hn : Even n) (ε : ZMod 2) :
    centralKernel m n hn ε = ⊥ :=
  CyclicCharacterLink.centralKernel_eq_bot_of_odd m hm _ _ _ (alternativeCharacter_half n hn ε)

/-- The actual diagonal intersection has order two at positive even left parameter. -/
theorem centralKernel_card_even (m n : ℕ) [NeZero m] (hm : Even m) (hn : Even n)
    (ε : ZMod 2) : Nat.card (centralKernel m n hn ε) = 2 :=
  CyclicCharacterLink.centralKernel_card_even m hm _ _ _ (alternativeCharacter_half n hn ε)

/-- The effective order in the odd branch does not require coprimality. -/
theorem effective_card_odd (m n : ℕ) [NeZero m] [NeZero n] (hm : Odd m) (hn : Even n)
    (ε : ZMod 2) : Nat.card (Effective m n hn ε) = 4 * m * n := by
  rw [CyclicCharacterLink.effective_card_odd m hm _ _ _ (alternativeCharacter_half n hn ε),
    Nat.card_eq_fintype_card (α := QuaternionGroup n), card]
  ring

/-- The effective order in the even branch. -/
theorem effective_card_even (m n : ℕ) [NeZero m] [NeZero n] (hm : Even m) (hn : Even n)
    (ε : ZMod 2) : Nat.card (Effective m n hn ε) = 2 * m * n := by
  rw [CyclicCharacterLink.effective_card_even m hm _ _ _ (alternativeCharacter_half n hn ε),
    Nat.card_eq_fintype_card (α := QuaternionGroup n), card]
  have h : m * (4 * n) = (2 * m * n) * 2 := by ring
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end QuaternionGroup.AlternativeLink
