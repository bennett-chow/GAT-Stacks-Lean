/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.ParityLinkSubgroups
import RicciFlow.GroupTheory.Quaternion.CyclicCover
import Mathlib.Data.Nat.Prime.Basic

/-! # Concrete cyclic generators of the effective parity link -/

namespace QuaternionGroup.ParityLink

private def rawTwo (m n : ℕ) (q : QuaternionGroup n) (hq : parity n q = 1) : subgroup m n :=
  ⟨(Multiplicative.ofAdd (2 : ZMod (4 * m)), q), by
    change Multiplicative.ofAdd
      (ZMod.castHom (by omega : 2 ∣ 4 * m) (ZMod 2) (2 : ZMod (4 * m))) = parity n q
    rw [map_ofNat, hq]
    decide⟩

private def rawOne (m n : ℕ) (i : Fin n) : subgroup m n :=
  ⟨(Multiplicative.ofAdd (1 : ZMod (4 * m)), xa i.val), by
    change Multiplicative.ofAdd
      (ZMod.castHom (by omega : 2 ∣ 4 * m) (ZMod 2) (1 : ZMod (4 * m))) =
        Multiplicative.ofAdd (1 : ZMod 2)
    rw [map_one]⟩

private theorem orderOf_left_two (m : ℕ) [NeZero m] :
    orderOf (Multiplicative.ofAdd (2 : ZMod (4 * m))) = 2 * m := by
  rw [orderOf_ofAdd_eq_addOrderOf]
  change addOrderOf ((2 : ℕ) : ZMod (4 * m)) = _
  rw [ZMod.addOrderOf_coe 2 (Nat.mul_ne_zero (by decide) (NeZero.ne m)),
    Nat.gcd_eq_right_iff_dvd.mpr (by omega : 2 ∣ 4 * m)]
  omega

private theorem orderOf_mk_of_pow_ne_diagonal (m n : ℕ) (g : subgroup m n)
    (hg : ∀ r : ℕ, g ^ r ≠ diagonal m n) :
    orderOf (QuotientGroup.mk' (centralKernel m n) g) = orderOf g := by
  rw [orderOf_eq_orderOf_iff]
  intro r
  rw [← map_pow]
  change ((g ^ r : subgroup m n) : Effective m n) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (g ^ r = 1 ∨ g ^ r = diagonal m n) ↔ g ^ r = 1
  exact or_iff_left (hg r)

private theorem rawRotation_pow_ne_diagonal (m n : ℕ) (hm : Even m) (hn : Odd n)
    (r : ℕ) : rawTwo m n (a 1) rfl ^ r ≠ diagonal m n := by
  intro h
  have hl := congrArg (fun g : subgroup m n => g.val.1.toAdd) h
  change r • (2 : ZMod (4 * m)) = 2 * m at hl
  rw [nsmul_eq_mul] at hl
  have h4 := congrArg (ZMod.castHom (by omega : 4 ∣ 4 * m) (ZMod 4)) hl
  simp only [map_mul, map_natCast, map_ofNat] at h4
  have hlmod := (ZMod.natCast_eq_natCast_iff (r * 2) (2 * m) 4).mp
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h4)
  have hr := congrArg (fun g : subgroup m n => g.val.2) h
  change (a 1 : QuaternionGroup n) ^ r = a n at hr
  rw [a_one_pow] at hr
  have h2 := congrArg (ZMod.castHom (by omega : 2 ∣ 2 * n) (ZMod 2)) (a.inj hr)
  simp only [map_natCast] at h2
  have hrmod := (ZMod.natCast_eq_natCast_iff r n 2).mp h2
  obtain ⟨s, hs⟩ := hm
  obtain ⟨t, ht⟩ := hn
  change (r * 2) % 4 = (2 * m) % 4 at hlmod
  change r % 2 = n % 2 at hrmod
  omega

private theorem rawOff_pow_ne_diagonal (m n : ℕ) [NeZero n] (hm : Even m)
    (i : Fin n) (r : ℕ) : rawOne m n i ^ r ≠ diagonal m n := by
  intro h
  have hl := congrArg (fun g : subgroup m n => g.val.1.toAdd) h
  change r • (1 : ZMod (4 * m)) = 2 * m at hl
  rw [nsmul_eq_mul, mul_one] at hl
  have h4 := congrArg (ZMod.castHom (by omega : 4 ∣ 4 * m) (ZMod 4)) hl
  simp only [map_mul, map_natCast, map_ofNat] at h4
  have hlmod := (ZMod.natCast_eq_natCast_iff r (2 * m) 4).mp
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h4)
  have hr := congrArg (fun g : subgroup m n => g.val.2) h
  change (xa (i.val : ZMod (2 * n))) ^ r = a n at hr
  rw [← xa_sq (i.val : ZMod (2 * n))] at hr
  have hrmod := (pow_inj_mod (x := xa (i.val : ZMod (2 * n)))).mp hr
  rw [orderOf_xa] at hrmod
  obtain ⟨s, hs⟩ := hm
  change r % 4 = (2 * m) % 4 at hlmod
  omega

/-- The class of `(2,1)`, generating the common descended subgroup. -/
def centralClass (m n : ℕ) : Effective m n :=
  QuotientGroup.mk' (centralKernel m n) (rawTwo m n 1 (map_one _))

/-- The class of `(2,a 1)`, generating the descended rotation subgroup on the free domain. -/
def rotationClass (m n : ℕ) : Effective m n :=
  QuotientGroup.mk' (centralKernel m n) (rawTwo m n (a 1) rfl)

/-- The class of `(1,xa i)`, indexed without repeating opposite right generators. -/
def offClass (m n : ℕ) (i : Fin n) : Effective m n :=
  QuotientGroup.mk' (centralKernel m n) (rawOne m n i)

theorem orderOf_centralClass (m n : ℕ) [NeZero m] [NeZero n] :
    orderOf (centralClass m n) = 2 * m := by
  have hno : ∀ r : ℕ, rawTwo m n 1 (map_one _) ^ r ≠ diagonal m n := by
    intro r h
    have hr := congrArg (fun g : subgroup m n => g.val.2) h
    change (1 : QuaternionGroup n) ^ r = a n at hr
    rw [one_pow] at hr
    exact centralSign_ne_one n hr.symm
  rw [centralClass, orderOf_mk_of_pow_ne_diagonal m n _ hno, ← Subgroup.orderOf_coe]
  change orderOf (Multiplicative.ofAdd (2 : ZMod (4 * m)), (1 : QuaternionGroup n)) = _
  rw [Prod.orderOf_mk, orderOf_left_two, orderOf_one, Nat.lcm_one_right]

theorem orderOf_rotationClass (m n : ℕ) [NeZero m] (hm : Even m) (hcop : m.Coprime n) :
    orderOf (rotationClass m n) = 2 * m * n := by
  have hn : Odd n := (hcop.of_dvd_left (even_iff_two_dvd.mp hm)).odd_of_left
  rw [rotationClass, orderOf_mk_of_pow_ne_diagonal m n _
    (rawRotation_pow_ne_diagonal m n hm hn), ← Subgroup.orderOf_coe]
  change orderOf (Multiplicative.ofAdd (2 : ZMod (4 * m)), (a 1 : QuaternionGroup n)) = _
  rw [Prod.orderOf_mk, orderOf_left_two, orderOf_a_one, Nat.lcm_mul_left, hcop.lcm_eq_mul]
  exact (Nat.mul_assoc 2 m n).symm

theorem orderOf_offClass (m n : ℕ) [NeZero n] (hm : Even m) (i : Fin n) :
    orderOf (offClass m n i) = 4 * m := by
  rw [offClass, orderOf_mk_of_pow_ne_diagonal m n _
    (rawOff_pow_ne_diagonal m n hm i), ← Subgroup.orderOf_coe]
  change orderOf (Multiplicative.ofAdd (1 : ZMod (4 * m)), xa (i.val : ZMod (2 * n))) = _
  rw [Prod.orderOf_mk, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, orderOf_xa,
    Nat.lcm_eq_left (by omega : 4 ∣ 4 * m)]

theorem centralClass_mem_descended (m n : ℕ) :
    centralClass m n ∈ descendedSubgroup m n (centralSubgroup n) := by
  apply Subgroup.mem_map.mpr
  exact ⟨_, (centralSubgroup n).one_mem, rfl⟩

theorem rotationClass_mem_descended (m n : ℕ) :
    rotationClass m n ∈ descendedSubgroup m n (rotationSubgroup n) := by
  apply Subgroup.mem_map.mpr
  exact ⟨_, Subgroup.mem_zpowers _, rfl⟩

theorem offClass_mem_descended (m n : ℕ) (i : Fin n) :
    offClass m n i ∈ descendedSubgroup m n (offSubgroup n i) := by
  apply Subgroup.mem_map.mpr
  exact ⟨_, Subgroup.mem_zpowers _, rfl⟩

end QuaternionGroup.ParityLink
