/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilySubgroups
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCover

/-! # Concrete generators in the linked tetrahedral quotient -/

namespace BinaryTetrahedral.TetrahedralLinkFamily

private def rawThree (n : ℕ) (q : Group) (hq : cubicCharacter q = 1) : subgroup n :=
  ⟨(Multiplicative.ofAdd (3 : ZMod (18 * n)), q), by
    change Multiplicative.ofAdd
      (ZMod.castHom (by omega : 3 ∣ 18 * n) (ZMod 3) (3 : ZMod (18 * n))) = cubicCharacter q
    rw [map_ofNat, hq]
    decide⟩

private def rawOne (n : ℕ) (q : Group)
    (hq : cubicCharacter q = Multiplicative.ofAdd (1 : ZMod 3)) : subgroup n :=
  ⟨(Multiplicative.ofAdd (1 : ZMod (18 * n)), q), by
    change Multiplicative.ofAdd
      (ZMod.castHom (by omega : 3 ∣ 18 * n) (ZMod 3) (1 : ZMod (18 * n))) = cubicCharacter q
    rw [map_one, hq]⟩

private theorem orderOf_left_three (n : ℕ) [NeZero n] :
    orderOf (Multiplicative.ofAdd (3 : ZMod (18 * n))) = 6 * n := by
  rw [orderOf_ofAdd_eq_addOrderOf]
  change addOrderOf ((3 : ℕ) : ZMod (18 * n)) = _
  rw [ZMod.addOrderOf_coe 3 (Nat.mul_ne_zero (by decide) (NeZero.ne n)),
    Nat.gcd_eq_right_iff_dvd.mpr (by omega : 3 ∣ 18 * n)]
  omega

private theorem lcm_six_four (n : ℕ) (hn : Odd n) : Nat.lcm (6 * n) 4 = 12 * n := by
  have hc : (3 * n).Coprime 2 := (by decide : Nat.Coprime 3 2).mul_left hn.coprime_two_right
  calc
    Nat.lcm (6 * n) 4 = Nat.lcm (2 * (3 * n)) (2 * 2) := by congr 1; omega
    _ = 2 * Nat.lcm (3 * n) 2 := Nat.lcm_mul_left _ _ _
    _ = 12 * n := by rw [hc.lcm_eq_mul]; ring

private theorem orderOf_rawThree (n : ℕ) [NeZero n] (hn : Odd n) (q : Group)
    (hq : cubicCharacter q = 1) (ho : orderOf q = 4) :
    orderOf (rawThree n q hq) = 12 * n := by
  rw [← Subgroup.orderOf_coe]
  change orderOf (Multiplicative.ofAdd (3 : ZMod (18 * n)), q) = _
  rw [Prod.orderOf_mk, orderOf_left_three, ho, lcm_six_four n hn]

private theorem rawThree_pow_ne_diagonal (n : ℕ) (hn : Odd n) (q : Group)
    (hq : cubicCharacter q = 1) (ho : orderOf q = 4) (hsq : q ^ 2 = centralSign)
    (r : ℕ) : rawThree n q hq ^ r ≠ diagonal n := by
  intro h
  have hl := congrArg (fun g : subgroup n => g.val.1.toAdd) h
  change r • (3 : ZMod (18 * n)) = 9 * n at hl
  rw [nsmul_eq_mul] at hl
  have h2 := congrArg (ZMod.castHom (by omega : 2 ∣ 18 * n) (ZMod 2)) hl
  have hn2 : (n : ZMod 2) = 1 := by
    obtain ⟨s, rfl⟩ := hn
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  simp only [map_mul, map_natCast, map_ofNat, hn2] at h2
  rw [show (3 : ZMod 2) = 1 by decide, show (9 : ZMod 2) = 1 by decide, mul_one] at h2
  have hr := (pow_inj_mod (x := q)).mp
    ((congrArg (fun g : subgroup n => g.val.2) h).trans hsq.symm)
  rw [ho] at hr
  have hmod := (ZMod.natCast_eq_natCast_iff r 1 2).mp h2
  change r % 2 = 1 % 2 at hmod
  omega

private theorem orderOf_mk_of_pow_ne_diagonal (n : ℕ) (g : subgroup n)
    (hg : ∀ r : ℕ, g ^ r ≠ diagonal n) :
    orderOf (QuotientGroup.mk' (centralKernel n) g) = orderOf g := by
  rw [orderOf_eq_orderOf_iff]
  intro r
  rw [← map_pow]
  change ((g ^ r : subgroup n) : Effective n) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (g ^ r = 1 ∨ g ^ r = diagonal n) ↔ g ^ r = 1
  exact or_iff_left (hg r)

private theorem orderOf_coordinate_class (n : ℕ) [NeZero n] (hn : Odd n) (q : Group)
    (hq : cubicCharacter q = 1) (ho : orderOf q = 4) (hsq : q ^ 2 = centralSign) :
    orderOf (QuotientGroup.mk' (centralKernel n) (rawThree n q hq)) = 12 * n := by
  rw [orderOf_mk_of_pow_ne_diagonal n _ (rawThree_pow_ne_diagonal n hn q hq ho hsq),
    orderOf_rawThree n hn q hq ho]

private theorem orderOf_half_class (n : ℕ) [NeZero n] (q : Group)
    (hq : cubicCharacter q = Multiplicative.ofAdd (1 : ZMod 3)) (ho : orderOf q = 3) :
    orderOf (QuotientGroup.mk' (centralKernel n) (rawOne n q hq)) = 18 * n := by
  have hno : ∀ r : ℕ, rawOne n q hq ^ r ≠ diagonal n := by
    intro r h
    have hr := congrArg (fun g : subgroup n => g.val.2) h
    change q ^ r = centralSign at hr
    have he : centralSign ^ 3 = 1 := by
      rw [← hr, ← pow_mul, Nat.mul_comm r 3, pow_mul, ← ho, pow_orderOf_eq_one, one_pow]
    have hne : centralSign ^ 3 ≠ 1 := by decide +kernel
    exact hne he
  rw [orderOf_mk_of_pow_ne_diagonal n _ hno, ← Subgroup.orderOf_coe]
  change orderOf (Multiplicative.ofAdd (1 : ZMod (18 * n)), q) = _
  rw [Prod.orderOf_mk, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, ho,
    Nat.lcm_eq_left (by omega : 3 ∣ 18 * n)]

private theorem orderOf_central_class (n : ℕ) [NeZero n] :
    orderOf (QuotientGroup.mk' (centralKernel n) (rawThree n 1 (map_one _))) = 6 * n := by
  have hno : ∀ r : ℕ, rawThree n 1 (map_one _) ^ r ≠ diagonal n := by
    intro r h
    have hr := congrArg (fun g : subgroup n => g.val.2) h
    change (1 : Group) ^ r = centralSign at hr
    rw [one_pow] at hr
    exact (by decide +kernel : centralSign ≠ 1) hr.symm
  rw [orderOf_mk_of_pow_ne_diagonal n _ hno, ← Subgroup.orderOf_coe]
  change orderOf (Multiplicative.ofAdd (3 : ZMod (18 * n)), (1 : Group)) = _
  rw [Prod.orderOf_mk, orderOf_left_three, orderOf_one, Nat.lcm_one_right]

/-- The class of `(3,1)`, generating the common descended central subgroup. -/
def centralClass (n : ℕ) : Effective n :=
  QuotientGroup.mk' (centralKernel n) (rawThree n 1 (map_one _))

/-- The class of `(3,i)`, `(3,j)`, or `(3,k)` in the actual effective group. -/
def coordinateClass (n : ℕ) (i : Fin 3) : Effective n :=
  QuotientGroup.mk' (centralKernel n)
    (rawThree n (coordinateGenerator i) (cubicCharacter_coordinateGenerator i))

/-- The class of `(1,u^4)` for a specified half-integral generator. -/
def halfClass (n : ℕ) (i : Fin 4) : Effective n :=
  QuotientGroup.mk' (centralKernel n)
    (rawOne n (halfGenerator i ^ 4) (cubicCharacter_halfGenerator_pow_four i))

theorem orderOf_centralClass (n : ℕ) [NeZero n] : orderOf (centralClass n) = 6 * n :=
  orderOf_central_class n

theorem orderOf_coordinateClass (n : ℕ) [NeZero n] (hn : Odd n) (i : Fin 3) :
    orderOf (coordinateClass n i) = 12 * n :=
  orderOf_coordinate_class n hn _ _ (orderOf_coordinateGenerator i) (coordinateGenerator_sq i)

theorem orderOf_halfClass (n : ℕ) [NeZero n] (i : Fin 4) :
    orderOf (halfClass n i) = 18 * n :=
  orderOf_half_class n _ _ (orderOf_halfGenerator_pow_four i)

theorem centralClass_mem_descended (n : ℕ) :
    centralClass n ∈ descendedSubgroup n centralSubgroup := by
  apply Subgroup.mem_map.mpr
  exact ⟨_, centralSubgroup.one_mem, rfl⟩

theorem coordinateClass_mem_descended (n : ℕ) (i : Fin 3) :
    coordinateClass n i ∈ descendedSubgroup n (coordinateSubgroup i) := by
  apply Subgroup.mem_map.mpr
  exact ⟨_, Subgroup.mem_zpowers _, rfl⟩

theorem halfClass_mem_descended (n : ℕ) (i : Fin 4) :
    halfClass n i ∈ descendedSubgroup n (halfSubgroup i) := by
  apply Subgroup.mem_map.mpr
  exact ⟨_, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 4, rfl⟩

end BinaryTetrahedral.TetrahedralLinkFamily
