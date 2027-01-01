/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.CyclicRepPowers
import RicciFlow.NumberTheory.ZMod.OddDouble

/-! # IndexTheory.SphericalCotangentDefect -/

namespace IndexTheory.SphericalCotangentDefect

open ZMod.OddDouble
open scoped Quaternion

/-- The specified character at even modulus restricts to the odd cyclic factor. -/
theorem cyclicRep_double (m : ℕ) [NeZero m] (a : ZMod m) :
    cyclicRep (2 * m) (Multiplicative.ofAdd ((2 * a.val : ℕ) : ZMod (2 * m))) =
      cyclicRep m (Multiplicative.ofAdd a) := by
  apply Subtype.ext
  change Quaternion.coeComplex (ZMod.toCircle (((2 * a.val : ℕ) : ZMod (2 * m))) : ℂ) =
    Quaternion.coeComplex (ZMod.toCircle a : ℂ)
  congr 1
  have h := ZMod.toCircle_divisor_natCast (dvd_mul_left m 2) a.val
  simpa only [Nat.mul_div_cancel _ (NeZero.pos m), ZMod.natCast_zmod_val] using
    congrArg (fun c : Circle => (c : ℂ)) h

/-- The actual even cyclic representation in its two explicit coordinates. -/
theorem cyclicRep_expansion (m : ℕ) [NeZero m] (a : ZMod m) (e : ZMod 2) :
    (cyclicRep (2 * m)
      (Multiplicative.ofAdd ((2 * a.val + m * e.val : ℕ) : ZMod (2 * m))) : ℍ) =
        (-1 : ℍ) ^ e.val * (cyclicRep m (Multiplicative.ofAdd a) : ℍ) := by
  fin_cases e
  · change (cyclicRep (2 * m)
      (Multiplicative.ofAdd ((2 * a.val + m * 0 : ℕ) : ZMod (2 * m))) : ℍ) =
        (-1 : ℍ) ^ 0 * (cyclicRep m (Multiplicative.ofAdd a) : ℍ)
    simpa only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul] using
      congrArg (fun u : unitary ℍ => (u : ℍ)) (cyclicRep_double m a)
  · change (cyclicRep (2 * m)
      (Multiplicative.ofAdd ((2 * a.val + m * 1 : ℕ) : ZMod (2 * m))) : ℍ) =
        (-1 : ℍ) ^ 1 * (cyclicRep m (Multiplicative.ofAdd a) : ℍ)
    simp only [Nat.mul_one, Nat.cast_add, pow_one]
    change (cyclicRep (2 * m)
      (Multiplicative.ofAdd ((2 * a.val : ℕ) : ZMod (2 * m)) *
        Multiplicative.ofAdd (m : ZMod (2 * m))) : ℍ) = _
    rw [map_mul]
    change (cyclicRep (2 * m) (Multiplicative.ofAdd ((2 * a.val : ℕ) : ZMod (2 * m))) : ℍ) *
      (cyclicRep (2 * m) (Multiplicative.ofAdd (m : ZMod (2 * m))) : ℍ) = _
    rw [cyclicRep_double, cyclicRep_half]
    simp

/-- The actual cyclic quaternion is the central sign times its half-residue factor. -/
theorem cyclicRep_decomposition (m : ℕ) [NeZero m] (hm : Odd m) (t : ZMod (2 * m)) :
    (cyclicRep (2 * m) (Multiplicative.ofAdd t) : ℍ) =
      (-1 : ℍ) ^ (parity m t).val *
        (cyclicRep m (Multiplicative.ofAdd (halfResidue m hm t)) : ℍ) := by
  conv_lhs => rw [reconstruct m hm t]
  exact cyclicRep_expansion m _ _

end IndexTheory.SphericalCotangentDefect
