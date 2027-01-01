/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import RicciFlow.Algebra.PureSubgroup

/-!
# Reduction modulo every positive integer detects purity

This is the algebraic interface for the natural coefficient diagrams in corrected CFSZ.
The homological construction of those diagrams remains separate.
-/

namespace ModN

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The map on quotients by multiples induced by an additive homomorphism. -/
def map (f : A →+ B) (n : ℕ) : ModN A n →+ ModN B n :=
  QuotientAddGroup.map
    (LinearMap.range (LinearMap.lsmul ℤ A n)).toAddSubgroup
    (LinearMap.range (LinearMap.lsmul ℤ B n)).toAddSubgroup f (by
      rintro _ ⟨a, rfl⟩
      exact ⟨f a, by simp⟩)

@[simp]
theorem map_mkQ (f : A →+ B) (n : ℕ) (a : A) :
    map f n (mkQ n a) = mkQ n (f a) := rfl

theorem mkQ_eq_zero_iff (n : ℕ) (a : A) :
    mkQ n a = 0 ↔ ∃ b : A, n • b = a := by
  change Submodule.Quotient.mk a = (0 : ModN A n) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  simp only [LinearMap.mem_range, LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul]

end ModN

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A]

/-- Purity is equivalent to injectivity after reduction modulo each positive integer. -/
theorem isPure_iff_modN_injective (K : AddSubgroup A) :
    K.IsPure ↔ ∀ n : ℕ, 0 < n → Function.Injective (ModN.map K.subtype n) := by
  constructor
  · intro hpure n hn
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    obtain ⟨k, rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ K n)).mkQ_surjective q
    change ModN.map K.subtype n (ModN.mkQ n k) = 0 at hq
    rw [ModN.map_mkQ, ModN.mkQ_eq_zero_iff] at hq
    obtain ⟨a, ha⟩ := hq
    have hna : n • a ∈ K := by rw [ha]; exact k.property
    obtain ⟨b, hb⟩ := hpure n hn a hna
    change ModN.mkQ n k = 0
    apply (ModN.mkQ_eq_zero_iff n k).mpr
    exact ⟨b, Subtype.ext (hb.trans ha)⟩
  · intro hinj n hn a ha
    let k : K := ⟨n • a, ha⟩
    have hk : ModN.map K.subtype n (ModN.mkQ n k) = 0 := by
      rw [ModN.map_mkQ, ModN.mkQ_eq_zero_iff]
      exact ⟨a, rfl⟩
    have hzero : ModN.mkQ n k = 0 :=
      hinj n hn (hk.trans (map_zero (ModN.map K.subtype n)).symm)
    obtain ⟨b, hb⟩ := (ModN.mkQ_eq_zero_iff n k).mp hzero
    exact ⟨b, congrArg Subtype.val hb⟩

end AddSubgroup
