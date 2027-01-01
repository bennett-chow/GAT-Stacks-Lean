/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.UniformTorusCertificates
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilyCard

/-! # Executable cyclic weights for the general cubic tetrahedral link -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.TetrahedralLinkFamily

private theorem weight_mul_inverse (n : ℕ) (hn : Odd n) :
    (6 * n + 1 : ZMod (72 * n)) * (30 * n + 1) = 1 := by
  obtain ⟨k, hk⟩ := hn
  have he : (6 * n + 1) * (30 * n + 1) = 1 + (72 * n) * (5 * k + 3) := by
    rw [hk]
    ring
  calc
    _ = (((6 * n + 1) * (30 * n + 1) : ℕ) : ZMod (72 * n)) := by push_cast; rfl
    _ = 1 := by rw [he]; push_cast; rw [show (72 : ZMod (72 * n)) * n = 0 by
                  exact_mod_cast ZMod.natCast_self (72 * n)]; ring

/-- The oriented exponent 6n+1 has the explicit inverse 30n+1 modulo 72n. -/
def tetrahedralLinkFamilyUnit (n : ℕ) (hn : Odd n) : (ZMod (72 * n))ˣ :=
  ⟨6 * n + 1, 30 * n + 1, weight_mul_inverse n hn, (mul_comm _ _).trans (weight_mul_inverse n hn)⟩

/-- Executable weights on the distinct cyclic subgroups of the actual effective quotient. -/
def tetrahedralLinkFamilyWeights (n : ℕ) [NeZero n] (hn : Odd n) :
    CyclicWeights (Effective n) :=
  uniformCyclicWeights (Effective n) (dvd_of_eq (by
    simpa only [Nat.card_eq_fintype_card] using effective_card n)) (tetrahedralLinkFamilyUnit n hn)

end RicciFlow.EtaSignature
