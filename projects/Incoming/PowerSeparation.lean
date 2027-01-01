/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! # Separation in one homogeneous degree

We identify degree n forms with A^n in the base ring. The vanishing ideal at
a point is recorded degree by degree. Only primeness on homogeneous elements
and contraction to the base are used. A split in one degree yields a split
to every order, by separating cubic monomials according to their majority.
-/

namespace MMPCheck

variable {R : Type*} [CommRing R]

/-- Homogeneous prime over I on the blowup of A, in the coordinates A^n. -/
structure FiberPrime (I A : Ideal R) where
  vanish : ℕ → Ideal R
  base : vanish 0 = I
  prime : ∀ {n m : ℕ} {x y : R}, x ∈ A ^ n → y ∈ A ^ m →
    (x * y ∈ vanish (n + m) ↔ x ∈ vanish n ∨ y ∈ vanish m)

variable {I A : Ideal R} (p q : FiberPrime I A)

/-- Changing a form by a multiple of I does not affect vanishing. -/
theorem fiber_ideal_le (n : ℕ) : I * A ^ n ≤ p.vanish n := by
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  have hx' : x ∈ A ^ 0 := by simp
  simpa using (p.prime hx' hy).mpr (Or.inl (p.base.symm ▸ hx))

/-- A nonvanishing linear form remains nonvanishing in every degree. -/
theorem fiber_power {h : R} (hh : h ∈ A) (hp : h ∉ p.vanish 1) (n : ℕ) :
    h ^ n ∉ p.vanish n := by
  have h1 : h ∈ A ^ 1 := by simpa using hh
  induction n with
  | zero =>
    rw [pow_zero]
    intro hz
    exact hp (by simpa using (p.prime (n := 0) (x := 1) (by simp) h1).mpr (Or.inl hz))
  | succ n ih =>
    rw [pow_succ, p.prime (Ideal.pow_mem_pow hh n) h1]
    exact not_or.mpr ⟨ih, hp⟩

/-- A decomposition of homogeneous forms with mixed products zero modulo
the k-th power of the base ideal. The two summands need not be disjoint. -/
def SplitForms (k : ℕ) : Prop :=
  ∃ (n : ℕ) (J L : Ideal R), J ⊔ L = A ^ n ∧ J ≤ p.vanish n ∧ L ≤ q.vanish n ∧
    J * L ≤ I ^ k * A ^ (n + n)

private theorem cubic_sum (J L C : Ideal R) (e : J ⊔ L = C) :
    J * J * C ⊔ L * L * C = C * C * C := by
  have hj : J ≤ C := le_sup_left.trans_eq e
  have hl : L ≤ C := le_sup_right.trans_eq e
  apply le_antisymm
  · exact sup_le (Ideal.mul_mono_left (Ideal.mul_mono hj hj))
      (Ideal.mul_mono_left (Ideal.mul_mono hl hl))
  have cross : J * L * C ≤ J * J * C ⊔ L * L * C := by
    conv_lhs => rhs; rw [← e]
    rw [Ideal.mul_sup]
    apply sup_le
    · rw [mul_right_comm]
      exact le_sup_of_le_left (Ideal.mul_mono_right hl)
    · rw [mul_comm J L, mul_right_comm]
      exact le_sup_of_le_right (Ideal.mul_mono_right hj)
  conv_lhs => lhs; rw [← e, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  rw [Ideal.sup_mul, Ideal.sup_mul, Ideal.sup_mul, mul_comm L J]
  exact sup_le (sup_le le_sup_left cross) (sup_le cross le_sup_right)

private theorem cubic_vanish (r : FiberPrime I A) {n : ℕ} {J : Ideal R}
    (hj : J ≤ A ^ n) (hv : J ≤ r.vanish n) :
    J * J * A ^ n ≤ r.vanish (n + n + n) := by
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  have hxx : x ∈ A ^ (n + n) := by
    rw [pow_add]
    exact Ideal.mul_mono hj hj hx
  apply (r.prime hxx hy).mpr
  exact Or.inl ((Ideal.mul_le.mpr fun a ha b hb =>
    (r.prime (hj ha) (hj hb)).mpr (Or.inl (hv ha))) hx)

/-- Cubing the degree block at least doubles the order of vanishing of
mixed products. This needs no assumption that the closed fiber is reduced. -/
theorem split_forms_order (h : SplitForms p q 1) (k : ℕ) (hk : 0 < k) :
    SplitForms p q k := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    obtain ⟨n, J, L, e, hj, hl, ht⟩ := ih
    refine ⟨n + n + n, J * J * A ^ n, L * L * A ^ n, ?_,
      cubic_vanish p (le_sup_left.trans_eq e) hj, cubic_vanish q (le_sup_right.trans_eq e) hl, ?_⟩
    · rw [pow_add, pow_add, cubic_sum J L _ e]
    rw [show J * J * A ^ n * (L * L * A ^ n) = (J * L) * (J * L) * (A ^ n * A ^ n) by ring]
    refine (Ideal.mul_mono_left (Ideal.mul_mono ht ht)).trans ?_
    rw [show I ^ k * A ^ (n + n) * (I ^ k * A ^ (n + n)) * (A ^ n * A ^ n) =
      I ^ (k + k) * A ^ (n + n + n + (n + n + n)) by simp only [pow_add]; ring]
    exact Ideal.mul_mono_left (Ideal.pow_le_pow_right (by omega))

end MMPCheck
