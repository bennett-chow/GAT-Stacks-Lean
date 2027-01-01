/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ParityLinkedDefect
import RicciFlow.NumberTheory.DedekindSum.HalfPeriod

/-! # A single executable Dedekind sum for every free parity-linked action -/

namespace RicciFlow.EtaSignature

/-- The canonical distinct-subgroup evaluator reduces to one full Dedekind sum. -/
theorem parityLinkedEta_eq_singleDedekind (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n) :
    parityLinkedEta m n hcop = 1 / 2 -
      2 * DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m * n) := by
  rw [parityLinkedEta_eq_dedekind m n hm hcop]
  have h := DedekindSum.dedekindSumRat_half_period_combination m
    (ZMod.linkedCrtExponent hcop) (NeZero.pos m) (ZMod.linkedCrtExponent_mod_left hcop)
  linarith

/-- Fast exact evaluation; its geometric correctness is proved below via the
unchanged canonical quotient evaluator and its matrix-tied certificates. -/
def parityLinkedEtaFast (m n : ℕ) (hcop : (4 * m).Coprime n) : ℚ :=
  1 / 2 - 2 * DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m * n)

/-- The fast algorithm agrees with the accepted distinct-cyclic-subgroup algorithm
on precisely the classified positive free parameter domain. -/
theorem parityLinkedEtaFast_eq (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n) :
    parityLinkedEtaFast m n hcop = parityLinkedEta m n hcop :=
  (parityLinkedEta_eq_singleDedekind m n hm hcop).symm

/-- The fast rational value equals the intrinsic defect of the actual SO(4) action. -/
theorem parityLinkedEtaFast_eq_cotangentDefect (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n) :
    (parityLinkedEtaFast m n hcop : ℝ) =
      IndexTheory.SphericalCotangentDefect.cotangentDefect
        (IndexTheory.SphericalCotangentDefect.parityLinkedAction m n) := by
  rw [parityLinkedEtaFast_eq m n hm hcop]
  exact parityLinkedEta_eq_cotangentDefect m n hm hcop

/-- The boundary `n = 1` is included in the actual family formula. -/
theorem parityLinkedEta_one (m : ℕ) [NeZero m] (hm : Even m) :
    parityLinkedEta m 1 (Nat.coprime_one_right _) =
      1 - (m : ℚ) / 3 - 1 / (6 * (m : ℚ)) := by
  rw [parityLinkedEta_eq_singleDedekind m 1 hm]
  have hQ : DedekindSum.dedekindSumRat
      (ZMod.linkedCrtExponent (Nat.coprime_one_right (4 * m))) (2 * m) =
      DedekindSum.dedekindSumRat 1 (2 * m) := by
    apply DedekindSum.dedekindSumRat_congr
    simpa only [Int.cast_natCast, Int.cast_one, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (ZMod.linkedCrtExponent_mod_half_left (Nat.coprime_one_right (4 * m)))
  rw [Nat.mul_one, hQ, DedekindSum.dedekindSumRat_one _ (by have h := NeZero.pos m; omega)]
  push_cast
  ring

end RicciFlow.EtaSignature
