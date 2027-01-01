/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Homomorphisms of cyclic residue groups

The integer-representative proofs also cover modulus zero. In particular the
surjection divisor theorem does not assume a finite nonzero target modulus.
-/

namespace ZMod

/-- A homomorphism from a cyclic residue group is determined by its standard generator. -/
theorem characterHom_ext {k : ℕ} {G : Type*} [Group G]
    {f g : Multiplicative (ZMod k) →* G}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  apply MonoidHom.ext
  intro z
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective z.toAdd
  have hz : z = Multiplicative.ofAdd (a : ZMod k) :=
    Multiplicative.toAdd.injective ha.symm
  have he : Multiplicative.ofAdd (a : ZMod k) =
      (Multiplicative.ofAdd (1 : ZMod k)) ^ a := by
    rw [← ofAdd_zsmul, zsmul_one]
  rw [hz, he, map_zpow, map_zpow, h]

/-- Every cyclic endomorphism is multiplication by the image of the standard generator. -/
theorem characterHom_apply_eq_mul {k : ℕ}
    (f : Multiplicative (ZMod k) →* Multiplicative (ZMod k)) (z : Multiplicative (ZMod k)) :
    (f z).toAdd = (f (Multiplicative.ofAdd 1)).toAdd * z.toAdd := by
  let F : ZMod k →+ ZMod k := AddMonoidHom.toMultiplicative.symm f
  have h (x : ZMod k) : F 1 * x = F x := by
    rw [mul_comm, ← x.intCast_zmod_cast, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]
  exact (h z.toAdd).symm

/-- Surjectivity forces the endomorphism's scalar coefficient to be a unit. -/
theorem characterHom_isUnit_of_surjective {k : ℕ}
    (f : Multiplicative (ZMod k) →* Multiplicative (ZMod k))
    (hf : Function.Surjective f) : IsUnit (f (Multiplicative.ofAdd 1)).toAdd := by
  obtain ⟨b, hb⟩ := hf (Multiplicative.ofAdd 1)
  have he : (f (Multiplicative.ofAdd 1)).toAdd * b.toAdd = 1 :=
    (characterHom_apply_eq_mul f b).symm.trans (congrArg Multiplicative.toAdd hb)
  exact ⟨⟨_, b.toAdd, he, (mul_comm _ _).trans he⟩, rfl⟩

/-- An onto map between cyclic residue groups forces divisibility of their moduli. -/
theorem dvd_of_surjective_characterHom {k d : ℕ}
    (f : Multiplicative (ZMod k) →* Multiplicative (ZMod d))
    (hf : Function.Surjective f) : d ∣ k := by
  have hp (g : Multiplicative (ZMod k)) : g ^ k = 1 := by
    apply Multiplicative.toAdd.injective
    change k • g.toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨b, hb⟩ := hf (Multiplicative.ofAdd 1)
  have he : (Multiplicative.ofAdd (1 : ZMod d)) ^ k = 1 := by
    rw [← hb, ← map_pow, hp, map_one]
  apply (ZMod.natCast_eq_zero_iff k d).mp
  simpa only [toAdd_pow, toAdd_ofAdd,
    toAdd_one, nsmul_one] using congrArg Multiplicative.toAdd he

end ZMod
