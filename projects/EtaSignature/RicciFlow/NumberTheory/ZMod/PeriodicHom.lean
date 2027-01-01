/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # ZMod constructions for finite effective actions -/

namespace ZMod

/-- The homomorphism from a cyclic residue group specified by a periodic element.
This construction is computable and uses no order-of-element choice. -/
def periodicHom {G : Type*} [Group G] (k : ℕ) (x : G) (hx : x ^ k = 1) :
    Multiplicative (ZMod k) →* G :=
  (ZMod.lift k ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    change x ^ (k : ℤ) = 1
    simpa only [zpow_natCast] using hx⟩).toMultiplicativeLeft

/-- The residue homomorphism sends an integral exponent to the corresponding power. -/
theorem periodicHom_int {G : Type*} [Group G] (k : ℕ) (x : G)
    (hx : x ^ k = 1) (a : ℤ) :
    periodicHom k x hx (Multiplicative.ofAdd (a : ZMod k)) = x ^ a := by
  simp [periodicHom]

/-- On a finite residue group the canonical periodic homomorphism uses the
canonical natural-number representative. -/
theorem periodicHom_apply {G : Type*} [Group G] (k : ℕ) [NeZero k]
    (x : G) (hx : x ^ k = 1) (a : Multiplicative (ZMod k)) :
    periodicHom k x hx a = x ^ a.toAdd.val := by
  have h := periodicHom_int k x hx (a.toAdd.val : ℤ)
  simpa only [Int.cast_natCast, natCast_zmod_val, ofAdd_toAdd, zpow_natCast] using h

end ZMod
