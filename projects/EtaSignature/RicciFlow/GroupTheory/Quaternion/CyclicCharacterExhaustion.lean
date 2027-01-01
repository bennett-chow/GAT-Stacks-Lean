/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.CharacterExhaustion
import RicciFlow.GroupTheory.Quaternion.QuarticLink
import RicciFlow.NumberTheory.ZMod.Characters
import Mathlib.Tactic.IntervalCases

/-! # Exhaustion of cyclic quotient characters of generalized quaternion groups

The order statements quantify over every target modulus, including zero. The
normalized maps are the actual accepted parity, quartic and alternative maps.
Non-surjective characters remain covered by the universal factorizations.
-/

namespace QuaternionGroup

variable {n d : ℕ}

private theorem factor_surjective {G H K : Type*} [Group G] [Group H] [Group K]
    (p : G →* H) (F : H →* K) (f : G →* K) (h : F.comp p = f)
    (hf : Function.Surjective f) : Function.Surjective F := by
  intro k
  obtain ⟨g, hg⟩ := hf k
  exact ⟨p g, (DFunLike.congr_fun h g).trans hg⟩

/-- At odd parameters the only onto cyclic target orders are one, two and four. -/
theorem surjective_cyclic_character_order_odd (hn : Odd n)
    (f : QuaternionGroup n →* Multiplicative (ZMod d)) (hf : Function.Surjective f) :
    d = 1 ∨ d = 2 ∨ d = 4 := by
  have hF := factor_surjective (quarticCharacter n hn) (oddCharacterFactor f) f
    (oddCharacterFactor_comp f hn) hf
  have hd := ZMod.dvd_of_surjective_characterHom (oddCharacterFactor f) hF
  have hb : d ≤ 4 := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> simp_all

private theorem even_character_sq [NeZero n]
    (hn : Even n) {G : Type*} [CommGroup G] (f : QuaternionGroup n →* G)
    (g : QuaternionGroup n) : f g ^ 2 = 1 := by
  cases g with
  | a j =>
    rw [map_a_eq_pow, ← pow_mul, Nat.mul_comm j.val 2, pow_mul, commutative_map_a_one_sq, one_pow]
  | xa j =>
    rw [map_xa_eq_mul_pow, mul_pow, commutative_map_xa_zero_sq_of_even f hn, one_mul]
    rw [← pow_mul, Nat.mul_comm j.val 2, pow_mul, commutative_map_a_one_sq, one_pow]

/-- At even positive parameters an onto cyclic target has order one or two. -/
theorem surjective_cyclic_character_order_even [NeZero n] (hn : Even n)
    (f : QuaternionGroup n →* Multiplicative (ZMod d)) (hf : Function.Surjective f) :
    d = 1 ∨ d = 2 := by
  obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd 1)
  have he := even_character_sq hn f g
  rw [hg] at he
  have hz : ((2 : ℕ) : ZMod d) = 0 := by
    simpa only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_one] using
      congrArg Multiplicative.toAdd he
  have hd := (ZMod.natCast_eq_zero_iff 2 d).mp hz
  have hb : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> simp_all

/-- The order-one target admits only the trivial character. -/
theorem cyclicCharacter_one_eq (f : QuaternionGroup n →* Multiplicative (ZMod 1)) :
    f = 1 := by
  apply MonoidHom.ext
  intro g
  apply Multiplicative.toAdd.injective
  exact Subsingleton.elim _ _

private theorem binary_values (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  fin_cases z <;> decide

private theorem binary_surjective_ne_one
    (f : QuaternionGroup n →* Multiplicative (ZMod 2)) (hf : Function.Surjective f) : f ≠ 1 := by
  intro h
  obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd 1)
  rw [h] at hg
  exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) hg

/-- The actual parity map is the unique onto binary character at an odd parameter. -/
theorem surjective_binary_character_eq_parity (hn : Odd n)
    (f : QuaternionGroup n →* Multiplicative (ZMod 2)) (hf : Function.Surjective f) :
    f = parity n := by
  let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  have ha : f (a 1) = 1 := by
    have hs : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
    exact (commutative_map_xa_zero_sq_of_odd f hn).symm.trans (hs _)
  rcases binary_values (f (xa 0)) with hx | hx
  · exact (binary_surjective_ne_one f hf (hom_ext ha hx)).elim
  · apply hom_ext
    · exact ha
    · exact hx

/-- Every onto quartic character is one of the two actual accepted unit gluings. -/
theorem surjective_quartic_character_eq (hn : Odd n)
    (f : QuaternionGroup n →* Multiplicative (ZMod 4)) (hf : Function.Surjective f) :
    ∃ u : (ZMod 4)ˣ, f = QuarticLink.character n hn u := by
  have hF := factor_surjective (quarticCharacter n hn) (oddCharacterFactor f) f
    (oddCharacterFactor_comp f hn) hf
  obtain ⟨u, hu⟩ := ZMod.characterHom_isUnit_of_surjective (oddCharacterFactor f) hF
  refine ⟨u, ?_⟩
  apply MonoidHom.ext
  intro g
  apply Multiplicative.toAdd.injective
  calc
    (f g).toAdd = (oddCharacterFactor f (quarticCharacter n hn g)).toAdd :=
      congrArg Multiplicative.toAdd (DFunLike.congr_fun (oddCharacterFactor_comp f hn) g).symm
    _ = (oddCharacterFactor f (Multiplicative.ofAdd 1)).toAdd *
        (quarticCharacter n hn g).toAdd := ZMod.characterHom_apply_eq_mul _ _
    _ = (u : ZMod 4) * (quarticCharacter n hn g).toAdd := by rw [← hu]
    _ = (QuarticLink.character n hn u g).toAdd := rfl

/-- The three accepted binary characters exhaust all onto binary maps at even parameters. -/
theorem surjective_binary_character_even [NeZero n] (hn : Even n)
    (f : QuaternionGroup n →* Multiplicative (ZMod 2)) (hf : Function.Surjective f) :
    f = parity n ∨ f = alternativeCharacter n hn 0 ∨ f = alternativeCharacter n hn 1 := by
  rcases binary_values (f (a 1)) with ha | ha <;>
    rcases binary_values (f (xa 0)) with hx | hx
  · exact (binary_surjective_ne_one f hf (hom_ext ha hx)).elim
  · exact Or.inl (hom_ext ha hx)
  · right
    left
    apply hom_ext
    · simpa [alternativeCharacter_a, ZMod.OddDouble.parity] using ha
    · simpa [alternativeCharacter_xa, ZMod.OddDouble.parity] using hx
  · right
    right
    apply hom_ext
    · simpa [alternativeCharacter_a, ZMod.OddDouble.parity] using ha
    · simpa [alternativeCharacter_xa, ZMod.OddDouble.parity] using hx

end QuaternionGroup
