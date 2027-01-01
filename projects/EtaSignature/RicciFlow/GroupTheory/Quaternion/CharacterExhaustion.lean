/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.QuarticCharacter
import RicciFlow.GroupTheory.Quaternion.AlternativeCharacter
import RicciFlow.NumberTheory.ZMod.PeriodicHom
import Mathlib.Algebra.Group.Prod

/-! # Universal abelian characters of generalized quaternion groups

The actual quartic character is universal for odd positive parameters. For even
positive parameters the actual alternative-zero and parity characters form the
universal map to `C2 × C2`. All factors are explicit periodic homomorphisms.
-/

namespace QuaternionGroup

variable {n : ℕ} {G : Type*}

/-- The image of every rotation is determined by the rotation generator. -/
theorem map_a_eq_pow [NeZero n] [Monoid G] (f : QuaternionGroup n →* G)
    (j : ZMod (2 * n)) : f (a j) = f (a 1) ^ j.val := by
  rw [← map_pow, a_one_pow, ZMod.natCast_zmod_val]

/-- The images of the two standard generators determine each off-circle element. -/
theorem map_xa_eq_mul_pow [NeZero n] [Monoid G] (f : QuaternionGroup n →* G)
    (j : ZMod (2 * n)) : f (xa j) = f (xa 0) * f (a 1) ^ j.val := by
  rw [← map_a_eq_pow, ← map_mul, xa_mul_a, zero_add]

/-- Homomorphisms are determined by the two actual standard generators. -/
theorem hom_ext [NeZero n] [Monoid G] {f g : QuaternionGroup n →* G}
    (ha : f (a 1) = g (a 1)) (hx : f (xa 0) = g (xa 0)) : f = g := by
  ext j
  cases j with
  | a j => rw [map_a_eq_pow f j, map_a_eq_pow g j, ha]
  | xa j => rw [map_xa_eq_mul_pow f j, map_xa_eq_mul_pow g j, ha, hx]

/-- In any abelian target the rotation generator has square one. -/
theorem commutative_map_a_one_sq [CommGroup G] (f : QuaternionGroup n →* G) :
    f (a 1) ^ 2 = 1 := by
  have h : ((a 1 : QuaternionGroup n) * xa 0) * a 1 = xa 0 := by simp
  have hf := congrArg f h
  simp only [map_mul] at hf
  have he : f (xa 0) * (f (a 1) * f (a 1)) = f (xa 0) * 1 := by
    calc
      _ = (f (a 1) * f (xa 0)) * f (a 1) := by ac_rfl
      _ = f (xa 0) := hf
      _ = _ := (mul_one _).symm
  simpa only [pow_two] using mul_left_cancel he

/-- The second presentation relation holds in every target group. -/
theorem map_xa_zero_sq [Monoid G] (f : QuaternionGroup n →* G) :
    f (xa 0) ^ 2 = f (a 1) ^ n := by
  rw [← map_pow, xa_sq, ← a_one_pow, map_pow]

/-- The off-circle generator always has fourth power one. -/
theorem map_xa_zero_pow_four [Monoid G] (f : QuaternionGroup n →* G) :
    f (xa 0) ^ 4 = 1 := by rw [← map_pow, xa_pow_four, map_one]

/-- For an odd parameter, the rotation image is the square of the off-circle image. -/
theorem commutative_map_xa_zero_sq_of_odd [CommGroup G] (f : QuaternionGroup n →* G)
    (hn : Odd n) : f (xa 0) ^ 2 = f (a 1) := by
  rw [map_xa_zero_sq]
  obtain ⟨k, hk⟩ := hn
  calc
    _ = f (a 1) ^ (2 * k + 1) := congrArg (fun r => f (a 1) ^ r) hk
    _ = _ := by
      rw [pow_add, pow_mul, commutative_map_a_one_sq, one_pow, one_mul, pow_one]

/-- For an even parameter both standard generator images have square one. -/
theorem commutative_map_xa_zero_sq_of_even [CommGroup G] (f : QuaternionGroup n →* G)
    (hn : Even n) : f (xa 0) ^ 2 = 1 := by
  rw [map_xa_zero_sq]
  obtain ⟨k, hk⟩ := hn
  calc
    _ = f (a 1) ^ (2 * k) := congrArg (fun r => f (a 1) ^ r) (hk.trans (two_mul k).symm)
    _ = 1 := by rw [pow_mul, commutative_map_a_one_sq, one_pow]

/-- The explicit factor through the normalized quartic character. -/
def oddCharacterFactor [Group G] (f : QuaternionGroup n →* G) :
    Multiplicative (ZMod 4) →* G :=
  ZMod.periodicHom 4 (f (xa 0)) (map_xa_zero_pow_four f)

/-- Every abelian-target character factors through the actual quartic character. -/
theorem oddCharacterFactor_comp [CommGroup G]
    (f : QuaternionGroup n →* G) (hn : Odd n) :
    (oddCharacterFactor f).comp (quarticCharacter n hn) = f := by
  let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  apply hom_ext
  · change oddCharacterFactor f (quarticCharacter n hn (a 1)) = f (a 1)
    rw [quarticCharacter_a, map_one]
    change ZMod.periodicHom 4 (f (xa 0)) _ (Multiplicative.ofAdd 2) = _
    rw [ZMod.periodicHom_apply]
    exact commutative_map_xa_zero_sq_of_odd f hn
  · change oddCharacterFactor f (quarticCharacter n hn (xa 0)) = f (xa 0)
    rw [quarticCharacter_xa, map_zero]
    change ZMod.periodicHom 4 (f (xa 0)) _ (Multiplicative.ofAdd 1) = _
    rw [ZMod.periodicHom_apply]
    exact pow_one _

/-- The normalized quartic character has the full universal property for abelian targets. -/
theorem existsUnique_oddCharacterFactor [CommGroup G]
    (f : QuaternionGroup n →* G) (hn : Odd n) :
    ∃! F : Multiplicative (ZMod 4) →* G, F.comp (quarticCharacter n hn) = f := by
  refine ⟨oddCharacterFactor f, oddCharacterFactor_comp f hn, ?_⟩
  intro F hF
  ext z
  obtain ⟨g, rfl⟩ := quarticCharacter_surjective n hn z
  exact (DFunLike.congr_fun hF g).trans
    (DFunLike.congr_fun (oddCharacterFactor_comp f hn) g).symm

/-- The actual even-parameter abelian character, with rotation and off-circle coordinates. -/
def evenCharacterPair (n : ℕ) (hn : Even n) :
    QuaternionGroup n →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (alternativeCharacter n hn 0).prod (parity n)

/-- The rotation generator maps to the first standard basis element. -/
theorem evenCharacterPair_a_one (n : ℕ) (hn : Even n) :
    evenCharacterPair n hn (a 1) = (Multiplicative.ofAdd 1, 1) := by
  simp [evenCharacterPair, alternativeCharacter_a, parity, ZMod.OddDouble.parity]

/-- The off-circle generator maps to the second standard basis element. -/
theorem evenCharacterPair_xa_zero (n : ℕ) (hn : Even n) :
    evenCharacterPair n hn (xa 0) = (1, Multiplicative.ofAdd 1) := by
  simp [evenCharacterPair, alternativeCharacter_xa, parity, ZMod.OddDouble.parity]

/-- The two binary character coordinates are independent. -/
theorem evenCharacterPair_surjective (n : ℕ) (hn : Even n) :
    Function.Surjective (evenCharacterPair n hn) := by
  rintro ⟨r, s⟩
  fin_cases r <;> fin_cases s
  · exact ⟨1, map_one _⟩
  · exact ⟨xa 0, evenCharacterPair_xa_zero n hn⟩
  · exact ⟨a 1, evenCharacterPair_a_one n hn⟩
  · refine ⟨a 1 * xa 0, ?_⟩
    rw [map_mul, evenCharacterPair_a_one, evenCharacterPair_xa_zero]
    rfl

/-- The explicit factor is the product of the two binary periodic homomorphisms. -/
def evenCharacterFactor [CommGroup G] (f : QuaternionGroup n →* G) (hn : Even n) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* G :=
  (ZMod.periodicHom 2 (f (a 1)) (commutative_map_a_one_sq f)).coprod
    (ZMod.periodicHom 2 (f (xa 0)) (commutative_map_xa_zero_sq_of_even f hn))

/-- Every abelian-target character factors through the actual pair of binary characters. -/
theorem evenCharacterFactor_comp [NeZero n] [CommGroup G]
    (f : QuaternionGroup n →* G) (hn : Even n) :
    (evenCharacterFactor f hn).comp (evenCharacterPair n hn) = f := by
  apply hom_ext
  · change evenCharacterFactor f hn (evenCharacterPair n hn (a 1)) = _
    rw [evenCharacterPair_a_one]
    simp only [evenCharacterFactor, MonoidHom.coprod_apply, map_one, mul_one]
    rw [ZMod.periodicHom_apply]
    exact pow_one _
  · change evenCharacterFactor f hn (evenCharacterPair n hn (xa 0)) = _
    rw [evenCharacterPair_xa_zero]
    simp only [evenCharacterFactor, MonoidHom.coprod_apply, map_one, one_mul]
    rw [ZMod.periodicHom_apply]
    exact pow_one _

/-- The actual binary pair has the full universal property for abelian targets. -/
theorem existsUnique_evenCharacterFactor [NeZero n] [CommGroup G]
    (f : QuaternionGroup n →* G) (hn : Even n) :
    ∃! F : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* G,
      F.comp (evenCharacterPair n hn) = f := by
  refine ⟨evenCharacterFactor f hn, evenCharacterFactor_comp f hn, ?_⟩
  intro F hF
  ext z
  obtain ⟨g, rfl⟩ := evenCharacterPair_surjective n hn z
  exact (DFunLike.congr_fun hF g).trans
    (DFunLike.congr_fun (evenCharacterFactor_comp f hn) g).symm

end QuaternionGroup
