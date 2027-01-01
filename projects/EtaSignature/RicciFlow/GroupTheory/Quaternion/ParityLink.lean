/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.Parity
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Subgroup.Center

/-! # Parity-linked cyclic and generalized quaternion groups -/

namespace QuaternionGroup.ParityLink

/-- The parity character on the specified left cyclic factor. -/
def circleParity (m : ℕ) : Multiplicative (ZMod (4 * m)) →* Multiplicative (ZMod 2) :=
  (ZMod.castHom (by omega : 2 ∣ 4 * m) (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- The actual fiber product of the two parity characters. -/
def subgroup (m n : ℕ) : Subgroup (Multiplicative (ZMod (4 * m)) × QuaternionGroup n) :=
  ((circleParity m).comp (MonoidHom.fst _ _)).eqLocus
    ((QuaternionGroup.parity n).comp (MonoidHom.snd _ _))

instance decidableMem (m n : ℕ) :
    DecidablePred (fun g : Multiplicative (ZMod (4 * m)) × QuaternionGroup n =>
      g ∈ subgroup m n) :=
  fun g => inferInstanceAs (Decidable (circleParity m g.1 = QuaternionGroup.parity n g.2))

/-- The shared central sign before passing to the effective action. -/
def diagonal (m n : ℕ) : subgroup m n :=
  ⟨(Multiplicative.ofAdd (2 * m), QuaternionGroup.a n), by
    change Multiplicative.ofAdd
      ((ZMod.castHom (by omega : 2 ∣ 4 * m) (ZMod 2)) (2 * m : ZMod (4 * m))) =
      Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    rw [map_mul, map_ofNat]
    have ht : (2 : ZMod 2) = 0 := by decide
    rw [ht, zero_mul]⟩

private theorem half_add_half (k : ℕ) : (k : ZMod (2 * k)) + k = 0 := by
  simpa only [two_mul, Nat.cast_add] using ZMod.natCast_self (2 * k)

theorem diagonal_mul_self (m n : ℕ) : diagonal m n * diagonal m n = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · change Multiplicative.ofAdd ((2 * m : ZMod (4 * m)) + 2 * m) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    calc
      _ = ((4 * m : ℕ) : ZMod (4 * m)) := by push_cast; ring
      _ = 0 := ZMod.natCast_self _
  · change QuaternionGroup.a ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) = QuaternionGroup.a 0
    rw [half_add_half]

theorem diagonal_central (m n : ℕ) (g : subgroup m n) :
    g * diagonal m n = diagonal m n * g := by
  apply Subtype.ext
  apply Prod.ext
  · exact mul_comm _ _
  · change g.val.2 * QuaternionGroup.a n = QuaternionGroup.a n * g.val.2
    cases g.val.2 with
    | a k => simp [add_comm]
    | xa k =>
      simp only [xa_mul_a, a_mul_xa, QuaternionGroup.xa.injEq]
      apply (eq_sub_iff_add_eq).mpr
      rw [add_assoc, half_add_half, add_zero]

/-- The explicit diagonal subgroup. Its membership test uses only the finite group. -/
def centralKernel (m n : ℕ) : Subgroup (subgroup m n) where
  carrier := {g | g = 1 ∨ g = diagonal m n}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [diagonal_mul_self]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left (diagonal_mul_self m n))

instance decidableMemCentralKernel (m n : ℕ) :
    DecidablePred (fun g : subgroup m n => g ∈ centralKernel m n) :=
  fun g => inferInstanceAs (Decidable (g = 1 ∨ g = diagonal m n))

instance centralKernel_normal (m n : ℕ) : (centralKernel m n).Normal := by
  apply Subgroup.normal_of_le_center
  rintro a (rfl | rfl)
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_center_iff.mpr (diagonal_central m n)

/-- A transparent decision for this quotient relation. The pinned generic
decision transports data across an opaque equality; this equivalent decision
also reduces in the kernel, as required by exact certificate regressions. -/
instance (priority := 2000) decidableRelCentralKernel (m n : ℕ) :
    DecidableRel (QuotientGroup.leftRel (centralKernel m n)).r :=
  fun a b => decidable_of_iff (a⁻¹ * b ∈ centralKernel m n) QuotientGroup.leftRel_apply.symm

/-- The standard group quotient by the explicit diagonal subgroup. -/
abbrev Effective (m n : ℕ) := subgroup m n ⧸ centralKernel m n

/-- Equality uses the same explicit quotient relation, without an opaque proof cast. -/
instance (priority := 2000) decidableEqEffective (m n : ℕ) : DecidableEq (Effective m n) :=
  @Quotient.decidableEq _ (QuotientGroup.leftRel (centralKernel m n))
    (decidableRelCentralKernel m n)

end QuaternionGroup.ParityLink
