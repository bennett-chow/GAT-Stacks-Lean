/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.ParityLinkedKernel
import Mathlib.Data.Nat.Prime.Basic

/-! # Sharp freeness for the parity-linked binary-dihedral family -/

namespace IndexTheory.SphericalCotangentDefect

open QuaternionGroup.ParityLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private theorem quotient_fixed_of_re (m n : ℕ) [NeZero m] [NeZero n]
    (g : subgroup m n) (hg : g ∉ centralKernel m n)
    (hre : (cyclicRep (4 * m) g.val.1 : ℍ).re = (binaryDihedralRep n g.val.2 : ℍ).re) :
    ∃ a : Effective m n, a ≠ 1 ∧ ∃ x : S3, parityLinkedAction m n a (x : E4) = x := by
  obtain ⟨x, hx⟩ := (exists_quaternionTwoSidedAction_fixed_iff _ _).mpr hre
  refine ⟨QuotientGroup.mk g, ?_, x, hx⟩
  exact fun h => hg ((QuotientGroup.eq_one_iff g).mp h)

/-- Every odd left parameter has a nonidentity off-circle sphere stabilizer. -/
theorem exists_parityLinkedAction_fixed_of_odd (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Odd m) :
    ∃ a : Effective m n, a ≠ 1 ∧ ∃ x : S3, parityLinkedAction m n a (x : E4) = x := by
  let g : subgroup m n := ⟨(Multiplicative.ofAdd (m : ZMod (4 * m)), QuaternionGroup.xa 0), by
    change Multiplicative.ofAdd (ZMod.castHom (by omega) (ZMod 2)
      (m : ZMod (4 * m))) = Multiplicative.ofAdd 1
    rw [map_natCast]
    apply congrArg Multiplicative.ofAdd
    exact hm.natCast_zmod_two⟩
  apply quotient_fixed_of_re m n g
  · rintro (h | h)
    all_goals
      have hq := congrArg (fun a : subgroup m n => a.val.2) h
      cases hq
  · change (cyclicRep (4 * m) (Multiplicative.ofAdd (m : ZMod (4 * m))) : ℍ).re =
      (binaryDihedralRep n (QuaternionGroup.xa 0) : ℍ).re
    rw [cyclicRep_re, binaryDihedralRep_xa_re]
    change Real.cos (2 * Real.pi * ((m : ZMod (4 * m)).val : ℝ) /
      ((4 * m : ℕ) : ℝ)) = 0
    rw [ZMod.val_natCast_of_lt (by have h := NeZero.pos m; omega : m < 4 * m)]
    rw [← Real.cos_pi_div_two]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp
    ring

private theorem fixed_of_common_factor (p a b : ℕ) (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p * a)] [NeZero (p * b)] :
    ∃ g : Effective (p * a) (p * b), g ≠ 1 ∧
      ∃ x : S3, parityLinkedAction (p * a) (p * b) g (x : E4) = x := by
  let g : subgroup (p * a) (p * b) :=
    ⟨(Multiplicative.ofAdd ((2 * a : ℕ) : ZMod (4 * (p * a))),
      QuaternionGroup.a (b : ZMod (2 * (p * b)))), by
        change Multiplicative.ofAdd (ZMod.castHom (by omega) (ZMod 2)
          ((2 * a : ℕ) : ZMod (4 * (p * a)))) = Multiplicative.ofAdd 0
        rw [map_natCast]
        exact congrArg Multiplicative.ofAdd
          ((ZMod.natCast_eq_zero_iff (2 * a) 2).mpr (dvd_mul_right 2 a))⟩
  have hbn : b < p * b := by nlinarith
  have hb2 : b < 2 * (p * b) := by nlinarith
  have hn2 : p * b < 2 * (p * b) := by nlinarith
  apply quotient_fixed_of_re (p * a) (p * b) g
  · rintro (h | h)
    · have hq := congrArg (fun c : subgroup (p * a) (p * b) => c.val.2) h
      change QuaternionGroup.a (b : ZMod (2 * (p * b))) = QuaternionGroup.a 0 at hq
      have hv := congrArg ZMod.val (QuaternionGroup.a.inj hq)
      rw [ZMod.val_natCast_of_lt hb2, ZMod.val_zero] at hv
      omega
    · have hq := congrArg (fun c : subgroup (p * a) (p * b) => c.val.2) h
      change QuaternionGroup.a (b : ZMod (2 * (p * b))) =
        QuaternionGroup.a ((p * b : ℕ) : ZMod (2 * (p * b))) at hq
      have hv := congrArg ZMod.val (QuaternionGroup.a.inj hq)
      rw [ZMod.val_natCast_of_lt hb2, ZMod.val_natCast_of_lt hn2] at hv
      omega
  · change (cyclicRep (4 * (p * a))
      (Multiplicative.ofAdd ((2 * a : ℕ) : ZMod (4 * (p * a)))) : ℍ).re =
        (binaryDihedralRep (p * b) (QuaternionGroup.a (b : ZMod (2 * (p * b)))) : ℍ).re
    rw [cyclicRep_re, binaryDihedralRep_a_re]
    change Real.cos (2 * Real.pi * (((2 * a : ℕ) : ZMod (4 * (p * a))).val : ℝ) /
      ((4 * (p * a) : ℕ) : ℝ)) =
        Real.cos (2 * Real.pi * ((b : ZMod (2 * (p * b))).val : ℝ) /
          ((2 * (p * b) : ℕ) : ℝ))
    rw [ZMod.val_natCast_of_lt (by nlinarith : 2 * a < 4 * (p * a)),
      ZMod.val_natCast_of_lt hb2]
    congr 1
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring

/-- A common factor of the parameters produces a noncentral rotation stabilizer. -/
theorem exists_parityLinkedAction_fixed_of_not_coprime (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : ¬ m.Coprime n) :
    ∃ a : Effective m n, a ≠ 1 ∧ ∃ x : S3, parityLinkedAction m n a (x : E4) = x := by
  obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  obtain ⟨a, rfl⟩ := hpm
  obtain ⟨b, rfl⟩ := hpn
  have ha : 0 < a := by have h := NeZero.pos (p * a); nlinarith
  have hb : 0 < b := by have h := NeZero.pos (p * b); nlinarith
  exact fixed_of_common_factor p a b hp.one_lt ha hb

/-- The actual effective action is free exactly on the even coprime parameter pairs. -/
theorem parityLinkedAction_free_iff (m n : ℕ) [NeZero m] [NeZero n] :
    (∀ a : Effective m n, ∀ x : S3, parityLinkedAction m n a (x : E4) = x → a = 1) ↔
      Even m ∧ m.Coprime n := by
  constructor
  · intro hfree
    constructor
    · by_contra h
      obtain ⟨a, ha, x, hx⟩ := exists_parityLinkedAction_fixed_of_odd m n
        (Nat.not_even_iff_odd.mp h)
      exact ha (hfree a x hx)
    · by_contra h
      obtain ⟨a, ha, x, hx⟩ := exists_parityLinkedAction_fixed_of_not_coprime m n h
      exact ha (hfree a x hx)
  · rintro ⟨hm, hcop⟩
    have h2 : Nat.Coprime 2 n := hcop.of_dvd_left (even_iff_two_dvd.mp hm)
    have h4 : Nat.Coprime 4 n := by simpa using h2.mul_left h2
    exact parityLinkedAction_free m n hm (h4.mul_left hcop)

end IndexTheory.SphericalCotangentDefect
