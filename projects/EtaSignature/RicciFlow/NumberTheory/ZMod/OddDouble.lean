/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.ZMod.Units

/-! # ZMod.OddDouble -/

namespace ZMod.OddDouble

/-- Half the projected residue, using the inverse of two at odd modulus. -/
def halfResidue (m : ℕ) (hm : Odd m) : ZMod (2 * m) →+ ZMod m :=
  (AddMonoidHom.mulLeft
    (↑((ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹) : ZMod m)).comp
      (ZMod.castHom (dvd_mul_left m 2) (ZMod m)).toAddMonoidHom

/-- The residue modulo two in an even cyclic group. -/
def parity (m : ℕ) : ZMod (2 * m) →+ ZMod 2 :=
  (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)).toAddMonoidHom

/-- Doubling the half residue recovers the projected residue. -/
theorem two_mul_half (m : ℕ) (hm : Odd m) (t : ZMod (2 * m)) :
    2 * halfResidue m hm t = ZMod.castHom (dvd_mul_left m 2) (ZMod m) t := by
  have h : (2 : ZMod m) * ↑((ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹) = 1 := by
    simp
  change (2 : ZMod m) * ((↑((ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹) : ZMod m) * _) = _
  rw [← mul_assoc, h, one_mul]
  rfl

/-- The two residue coordinates reconstruct the original even-modulus element. -/
theorem reconstruct (m : ℕ) [NeZero m] (hm : Odd m) (t : ZMod (2 * m)) :
    t = (2 * (halfResidue m hm t).val + m * (parity m t).val : ℕ) := by
  have hm2 : (m : ZMod 2) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff m 1 2).mpr
    exact Nat.odd_iff.mp hm
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  apply (ZMod.natCast_eq_natCast_iff _ _ (2 * m)).mpr
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hm.coprime_two_left]
  constructor
  · apply (ZMod.natCast_eq_natCast_iff _ _ 2).mp
    rw [ZMod.natCast_val]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2,
      zero_mul, zero_add, hm2, one_mul, ZMod.natCast_zmod_val]
    rfl
  · apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    rw [ZMod.natCast_val]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val]
    exact (two_mul_half m hm t).symm

/-- The half residue is an explicit left inverse to doubling. -/
theorem half_double (m : ℕ) [NeZero m] (hm : Odd m) (a : ZMod m) :
    halfResidue m hm ((2 * a.val : ℕ) : ZMod (2 * m)) = a := by
  have h : (↑((ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹) : ZMod m) * 2 = 1 := by
    simp
  change ↑((ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹) *
    (ZMod.castHom (dvd_mul_left m 2) (ZMod m)) _ = _
  rw [map_natCast, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
    ← mul_assoc, h, one_mul]

/-- A doubled residue has even parity. -/
theorem parity_double (m : ℕ) (a : ZMod m) :
    parity m ((2 * a.val : ℕ) : ZMod (2 * m)) = 0 := by
  change (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) _ = 0
  rw [map_natCast, Nat.cast_mul]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [Nat.cast_ofNat, h2, zero_mul]

/-- The central sign has zero half residue. -/
theorem half_midpoint (m : ℕ) (hm : Odd m) :
    halfResidue m hm (m : ZMod (2 * m)) = 0 := by
  change (↑((ZMod.unitOfCoprime 2 hm.coprime_two_left)⁻¹) : ZMod m) *
    (ZMod.castHom (dvd_mul_left m 2) (ZMod m)) (m : ZMod (2 * m)) = 0
  rw [map_natCast, ZMod.natCast_self, mul_zero]

/-- At odd modulus the central sign has odd parity. -/
theorem parity_midpoint (m : ℕ) (hm : Odd m) :
    parity m (m : ZMod (2 * m)) = 1 := by
  change (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) _ = 1
  rw [map_natCast]
  exact (ZMod.natCast_eq_natCast_iff m 1 2).mpr (Nat.odd_iff.mp hm)

end ZMod.OddDouble
