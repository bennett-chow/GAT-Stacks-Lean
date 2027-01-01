/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.AlternativeCharacter
import RicciFlow.GroupTheory.Quaternion.Center
import RicciFlow.GroupTheory.Quotient.CharacterLink

/-! # The actual cyclic links of the two alternative quaternion characters -/

namespace QuaternionGroup.AlternativeLink

/-- The actual fiber product inside the specified cyclic and quaternion factors. -/
abbrev Raw (m n : ℕ) (hn : Even n) (ε : ZMod 2) :=
  CyclicCharacterLink.subgroup m (alternativeCharacter n hn ε)

/-- Raw membership is exactly the prescribed equality of binary characters. -/
theorem mem_raw_iff (m n : ℕ) (hn : Even n) (ε : ZMod 2)
    (g : Multiplicative (ZMod (2 * m)) × QuaternionGroup n) :
    g ∈ Raw m n hn ε ↔
      Multiplicative.ofAdd (ZMod.OddDouble.parity m g.1.toAdd) =
        alternativeCharacter n hn ε g.2 := Iff.rfl

/-- The actual intersection with the ambient shared-sign subgroup. -/
abbrev centralKernel (m n : ℕ) (hn : Even n) (ε : ZMod 2) :=
  CyclicCharacterLink.centralKernel m (alternativeCharacter n hn ε)
    ⟨a n, a_half_mem_center n⟩ (a_half_sq n)

/-- The canonical effective quotient with the inherited executable decisions. -/
abbrev Effective (m n : ℕ) (hn : Even n) (ε : ZMod 2) :=
  CyclicCharacterLink.Effective m (alternativeCharacter n hn ε)
    ⟨a n, a_half_mem_center n⟩ (a_half_sq n)

/-- Exact ambient coordinates of the algebraic kernel. -/
theorem mem_centralKernel_iff (m n : ℕ) (hn : Even n) (ε : ZMod 2) (g : Raw m n hn ε) :
    g ∈ centralKernel m n hn ε ↔
      g.val = 1 ∨ g.val = (Multiplicative.ofAdd (m : ZMod (2 * m)), a n) := Iff.rfl

/-- The negative diagonal belongs to the raw link exactly at even left parameter. -/
theorem diagonal_mem_iff (m n : ℕ) (hn : Even n) (ε : ZMod 2) :
    (Multiplicative.ofAdd (m : ZMod (2 * m)), a (n : ZMod (2 * n))) ∈ Raw m n hn ε ↔
      Even m := by
  rw [mem_raw_iff, alternativeCharacter_half]
  change Multiplicative.ofAdd ((ZMod.castHom (dvd_mul_right 2 m) (ZMod 2))
    (m : ZMod (2 * m))) = Multiplicative.ofAdd 0 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff, map_natCast, ZMod.natCast_eq_zero_iff_even]

/-- Every left coordinate admits an off-circle partner, for either character. -/
theorem exists_off_mem (m n : ℕ) (hn : Even n) (ε : ZMod 2)
    (t : Multiplicative (ZMod (2 * m))) :
    ∃ j : ZMod (2 * n), (t, xa j) ∈ Raw m n hn ε := by
  obtain ⟨j, hj⟩ := alternativeCharacter_xa_surjective n hn ε
    (Multiplicative.ofAdd (ZMod.OddDouble.parity m t.toAdd))
  exact ⟨j, hj.symm⟩

end QuaternionGroup.AlternativeLink
