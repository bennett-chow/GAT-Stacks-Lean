/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.ParityLink
import Mathlib.GroupTheory.Index

/-! # Cardinalities of parity-linked effective quotients -/

namespace QuaternionGroup.ParityLink

private def discrepancy (m n : ℕ) :
    Multiplicative (ZMod (4 * m)) × QuaternionGroup n →* Multiplicative (ZMod 2) :=
  (circleParity m).comp (MonoidHom.fst _ _) /
    (QuaternionGroup.parity n).comp (MonoidHom.snd _ _)

private theorem discrepancy_ker (m n : ℕ) : (discrepancy m n).ker = subgroup m n := by
  ext g
  change circleParity m g.1 / QuaternionGroup.parity n g.2 = 1 ↔
    circleParity m g.1 = QuaternionGroup.parity n g.2
  exact div_eq_one

private theorem discrepancy_surjective (m n : ℕ) : Function.Surjective (discrepancy m n) := by
  intro z
  fin_cases z
  · refine ⟨(1, QuaternionGroup.a 0), ?_⟩
    change circleParity m 1 / 1 = 1
    simp
  · refine ⟨(1, QuaternionGroup.xa 0), ?_⟩
    change circleParity m 1 / Multiplicative.ofAdd (1 : ZMod 2) =
      Multiplicative.ofAdd (1 : ZMod 2)
    rw [map_one]
    change (0 : ZMod 2) - 1 = 1
    decide

/-- The parity fiber product has index two in the actual direct product. -/
theorem raw_card (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (subgroup m n) = 8 * m * n := by
  have h := Subgroup.card_ker_mul_card_of_surjective (discrepancy_surjective m n)
  rw [discrepancy_ker] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card, QuaternionGroup.card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card (subgroup m n) * 2 = (4 * m) * (4 * n) := by
      simpa only [Nat.card_eq_fintype_card] using h
    _ = (8 * m * n) * 2 := by ring

/-- The diagonal sign is nontrivial when the quaternion rotation modulus is positive. -/
theorem diagonal_ne_one (m n : ℕ) [NeZero n] : diagonal m n ≠ 1 := by
  intro h
  have hq := congrArg (fun g : subgroup m n => g.val.2) h
  change QuaternionGroup.a (n : ZMod (2 * n)) = QuaternionGroup.a 0 at hq
  have hz : (n : ZMod (2 * n)) = 0 := QuaternionGroup.a.inj hq
  have hd := (ZMod.natCast_eq_zero_iff n (2 * n)).mp hz
  have hn := NeZero.pos n
  have hle := Nat.le_of_dvd hn hd
  omega

/-- The explicit diagonal kernel contains exactly two elements. -/
theorem centralKernel_card (m n : ℕ) [NeZero n] :
    Nat.card (centralKernel m n) = 2 := by
  change ({(1 : subgroup m n), diagonal m n} : Set (subgroup m n)).ncard = 2
  exact Set.ncard_pair (diagonal_ne_one m n).symm

/-- The actual effective quotient has order 4mn. -/
theorem effective_card (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (Effective m n) = 4 * m * n := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (centralKernel m n)
  rw [raw_card, centralKernel_card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card (Effective m n) * 2 = 8 * m * n := h.symm
    _ = (4 * m * n) * 2 := by ring

end QuaternionGroup.ParityLink
