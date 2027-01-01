/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.AlternativeLinkedAction
import Mathlib.Data.Nat.Prime.Basic

/-! # Sharp sphere freeness for both alternative quaternion links -/

namespace IndexTheory.SphericalCotangentDefect

open QuaternionGroup.AlternativeLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private theorem quotient_fixed (m n : ℕ) [NeZero m] [NeZero n] (hn : Even n) (ε : ZMod 2)
    (g : Raw m n hn ε) (hg : g ∉ centralKernel m n hn ε)
    (hre : (cyclicRep (2 * m) g.val.1 : ℍ).re = (binaryDihedralRep n g.val.2 : ℍ).re) :
    ∃ a : Effective m n hn ε, a ≠ 1 ∧
      ∃ x : S3, alternativeLinkedAction m n hn ε a (x : E4) = x := by
  obtain ⟨x, hx⟩ := (exists_quaternionTwoSidedAction_fixed_iff _ _).mpr hre
  exact ⟨QuotientGroup.mk g, fun h => hg ((QuotientGroup.eq_one_iff g).mp h), x, hx⟩

private theorem fixed_even_parameter (a n : ℕ) [NeZero (2 * a)] [NeZero n]
    (hn : Even n) (ε : ZMod 2) :
    ∃ g : Effective (2 * a) n hn ε, g ≠ 1 ∧
      ∃ x : S3, alternativeLinkedAction (2 * a) n hn ε g (x : E4) = x := by
  obtain ⟨j, hj⟩ := exists_off_mem (2 * a) n hn ε
    (Multiplicative.ofAdd (a : ZMod (2 * (2 * a))))
  let g : Raw (2 * a) n hn ε :=
    ⟨(Multiplicative.ofAdd (a : ZMod (2 * (2 * a))), QuaternionGroup.xa j), hj⟩
  apply quotient_fixed (2 * a) n hn ε g
  · rw [mem_centralKernel_iff]
    rintro (h | h)
    all_goals
      have hq := congrArg Prod.snd h
      cases hq
  · change (cyclicRep (2 * (2 * a))
      (Multiplicative.ofAdd (a : ZMod (2 * (2 * a)))) : ℍ).re =
        (binaryDihedralRep n (QuaternionGroup.xa j) : ℍ).re
    rw [cyclicRep_re, binaryDihedralRep_xa_re]
    change Real.cos (2 * Real.pi * ((a : ZMod (2 * (2 * a))).val : ℝ) /
      ((2 * (2 * a) : ℕ) : ℝ)) = 0
    have ha : 0 < a := by have h := NeZero.pos (2 * a); omega
    rw [ZMod.val_natCast_of_lt (by omega : a < 2 * (2 * a)), ← Real.cos_pi_div_two]
    congr 1
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp

/-- Every positive even left parameter has an off-circle stabilizer outside the full kernel. -/
theorem exists_alternativeLinkedAction_fixed_of_even (m n : ℕ) [NeZero m] [NeZero n]
    (hn : Even n) (ε : ZMod 2) (hm : Even m) :
    ∃ g : Effective m n hn ε, g ≠ 1 ∧
      ∃ x : S3, alternativeLinkedAction m n hn ε g (x : E4) = x := by
  obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hm
  exact fixed_even_parameter a n hn ε

private theorem fixed_of_common_factor (p a b : ℕ) (hp : 2 < p)
    (ha : 0 < a) (hb : 0 < b) [NeZero (p * a)] [NeZero (p * b)]
    (hn : Even (p * b)) (ε : ZMod 2) :
    ∃ g : Effective (p * a) (p * b) hn ε, g ≠ 1 ∧
      ∃ x : S3, alternativeLinkedAction (p * a) (p * b) hn ε g (x : E4) = x := by
  let g : Raw (p * a) (p * b) hn ε :=
    ⟨(Multiplicative.ofAdd ((2 * a : ℕ) : ZMod (2 * (p * a))),
      QuaternionGroup.a ((2 * b : ℕ) : ZMod (2 * (p * b)))), by
        rw [mem_raw_iff, QuaternionGroup.alternativeCharacter_a]
        change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 (p * a)) (ZMod 2)
          ((2 * a : ℕ) : ZMod (2 * (p * a)))) =
          Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 (p * b)) (ZMod 2)
            ((2 * b : ℕ) : ZMod (2 * (p * b))))
        apply congrArg Multiplicative.ofAdd
        rw [map_natCast, map_natCast]
        simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
  have hb2 : 2 * b < 2 * (p * b) := by nlinarith
  have hbn : 2 * b < p * b := by nlinarith
  have hn2 : p * b < 2 * (p * b) := by nlinarith
  apply quotient_fixed (p * a) (p * b) hn ε g
  · rw [mem_centralKernel_iff]
    rintro (h | h)
    · have hq := congrArg Prod.snd h
      change QuaternionGroup.a ((2 * b : ℕ) : ZMod (2 * (p * b))) = QuaternionGroup.a 0 at hq
      have hv := congrArg ZMod.val (QuaternionGroup.a.inj hq)
      rw [ZMod.val_natCast_of_lt hb2, ZMod.val_zero] at hv
      omega
    · have hq := congrArg Prod.snd h
      change QuaternionGroup.a ((2 * b : ℕ) : ZMod (2 * (p * b))) =
        QuaternionGroup.a ((p * b : ℕ) : ZMod (2 * (p * b))) at hq
      have hv := congrArg ZMod.val (QuaternionGroup.a.inj hq)
      rw [ZMod.val_natCast_of_lt hb2, ZMod.val_natCast_of_lt hn2] at hv
      omega
  · change (cyclicRep (2 * (p * a))
      (Multiplicative.ofAdd ((2 * a : ℕ) : ZMod (2 * (p * a)))) : ℍ).re =
        (binaryDihedralRep (p * b)
          (QuaternionGroup.a ((2 * b : ℕ) : ZMod (2 * (p * b)))) : ℍ).re
    rw [cyclicRep_re, binaryDihedralRep_a_re]
    change Real.cos (2 * Real.pi * (((2 * a : ℕ) : ZMod (2 * (p * a))).val : ℝ) /
      ((2 * (p * a) : ℕ) : ℝ)) =
        Real.cos (2 * Real.pi * (((2 * b : ℕ) : ZMod (2 * (p * b))).val : ℝ) /
          ((2 * (p * b) : ℕ) : ℝ))
    rw [ZMod.val_natCast_of_lt (by nlinarith : 2 * a < 2 * (p * a)),
      ZMod.val_natCast_of_lt hb2]
    congr 1
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp

/-- Shared factors also give actual stabilizers; the factor-two case uses the
off-circle witness rather than the diagonal pair removed by the quotient. -/
theorem exists_alternativeLinkedAction_fixed_of_not_coprime (m n : ℕ)
    [NeZero m] [NeZero n] (hn : Even n) (ε : ZMod 2) (hcop : ¬ m.Coprime n) :
    ∃ g : Effective m n hn ε, g ≠ 1 ∧
      ∃ x : S3, alternativeLinkedAction m n hn ε g (x : E4) = x := by
  by_cases hm : Even m
  · exact exists_alternativeLinkedAction_fixed_of_even m n hn ε hm
  · have hm2 : ¬ 2 ∣ m := fun h => hm (even_iff_two_dvd.mpr h)
    obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hp2 : 2 < p := by
      have hne : p ≠ 2 := fun h => hm2 (h ▸ hpm)
      have := hp.two_le
      omega
    obtain ⟨a, rfl⟩ := hpm
    obtain ⟨b, rfl⟩ := hpn
    have ha : 0 < a := by have h := NeZero.pos (p * a); nlinarith
    have hb : 0 < b := by have h := NeZero.pos (p * b); nlinarith
    exact fixed_of_common_factor p a b hp2 ha hb hn ε

/-- Sharp effective sphere freeness for both alternative binary characters. -/
theorem alternativeLinkedAction_free_iff (m n : ℕ) [NeZero m] [NeZero n]
    (hn : Even n) (ε : ZMod 2) :
    (∀ g : Effective m n hn ε, ∀ x : S3,
      alternativeLinkedAction m n hn ε g (x : E4) = x → g = 1) ↔
      Odd m ∧ m.Coprime n := by
  constructor
  · intro hfree
    constructor
    · by_contra hm
      obtain ⟨g, hg, x, hx⟩ := exists_alternativeLinkedAction_fixed_of_even m n hn ε
        (Nat.not_odd_iff_even.mp hm)
      exact hg (hfree g x hx)
    · by_contra hc
      obtain ⟨g, hg, x, hx⟩ := exists_alternativeLinkedAction_fixed_of_not_coprime m n hn ε hc
      exact hg (hfree g x hx)
  · rintro ⟨hm, hc⟩
    apply alternativeLinkedAction_free m n hn ε
    rw [QuaternionGroup.card]
    have h4 : m.Coprime 4 := by simpa using hm.coprime_two_right.pow_right 2
    exact h4.mul_right hc

end IndexTheory.SphericalCotangentDefect
