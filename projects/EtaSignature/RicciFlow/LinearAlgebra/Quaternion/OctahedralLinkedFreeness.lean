/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.OctahedralLinkedAction

/-! # Sharp sphere-freeness of cyclic–octahedral parity links -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryOctahedral BinaryOctahedral.ParityLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private theorem quotient_fixed (m : ℕ) [NeZero m] (g : Raw m)
    (hq : g.val.2 ≠ 1 ∧ g.val.2 ≠ centralSign)
    (hre : (cyclicRep (2 * m) g.val.1 : ℍ).re = (representation g.val.2 : ℍ).re) :
    ∃ a : Effective m, a ≠ 1 ∧ ∃ x : S3, octahedralLinkedAction m a (x : E4) = x := by
  obtain ⟨x, hx⟩ := (exists_quaternionTwoSidedAction_fixed_iff _ _).mpr hre
  refine ⟨QuotientGroup.mk g, ?_, x, hx⟩
  intro he
  have hk := (QuotientGroup.eq_one_iff g).mp he
  rcases (CyclicCharacterLink.mem_centralKernel_iff m _ _ _ g).mp hk with h | h
  · exact hq.1 (congrArg Prod.snd h)
  · exact hq.2 (congrArg Prod.snd h)

private theorem fixed_even_parameter (a : ℕ) [NeZero (2 * a)] :
    ∃ g : Effective (2 * a), g ≠ 1 ∧
      ∃ x : S3, octahedralLinkedAction (2 * a) g (x : E4) = x := by
  let q : Group := if Even a then pureI else pureDiagonal
  let g : Raw (2 * a) := ⟨(Multiplicative.ofAdd (a : ZMod (2 * (2 * a))), q), by
    change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 (2 * a)) (ZMod 2)
      (a : ZMod (2 * (2 * a)))) = BinaryOctahedral.parity q
    rw [map_natCast]
    by_cases ha : Even a
    · rw [show q = pureI from ite_eq_left ha, parity_pureI]
      exact congrArg Multiplicative.ofAdd
        ((ZMod.natCast_eq_zero_iff a 2).mpr (even_iff_two_dvd.mp ha))
    · rw [show q = pureDiagonal from ite_eq_right ha, parity_pureDiagonal]
      exact congrArg Multiplicative.ofAdd (Nat.not_even_iff_odd.mp ha).natCast_zmod_two⟩
  apply quotient_fixed (2 * a) g
  · change q ≠ 1 ∧ q ≠ centralSign
    dsimp [q]
    split_ifs <;> decide +kernel
  · change (cyclicRep (2 * (2 * a))
      (Multiplicative.ofAdd (a : ZMod (2 * (2 * a)))) : ℍ).re = (representation q : ℍ).re
    have hqre : (representation q : ℍ).re = 0 := by
      dsimp [q]
      split_ifs
      · exact representation_pureI_re
      · exact representation_pureDiagonal_re
    rw [hqre, cyclicRep_re]
    change Real.cos (2 * Real.pi * ((a : ZMod (2 * (2 * a))).val : ℝ) /
      ((2 * (2 * a) : ℕ) : ℝ)) = 0
    have ha : 0 < a := by have h := NeZero.pos (2 * a); omega
    rw [ZMod.val_natCast_of_lt (by omega : a < 2 * (2 * a)), ← Real.cos_pi_div_two]
    congr 1
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp

/-- Every positive even half-order has an actual nonidentity sphere stabilizer. -/
theorem exists_octahedralLinkedAction_fixed_of_even (m : ℕ) [NeZero m] (hm : Even m) :
    ∃ g : Effective m, g ≠ 1 ∧ ∃ x : S3, octahedralLinkedAction m g (x : E4) = x := by
  obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hm
  exact fixed_even_parameter a

private theorem fixed_third_parameter (a : ℕ) [NeZero (3 * a)] :
    ∃ g : Effective (3 * a), g ≠ 1 ∧
      ∃ x : S3, octahedralLinkedAction (3 * a) g (x : E4) = x := by
  let g : Raw (3 * a) :=
    ⟨(Multiplicative.ofAdd ((2 * a : ℕ) : ZMod (2 * (3 * a))), thirdTurn), by
      change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 (3 * a)) (ZMod 2)
        ((2 * a : ℕ) : ZMod (2 * (3 * a)))) = BinaryOctahedral.parity thirdTurn
      rw [map_natCast, parity_thirdTurn]
      exact congrArg Multiplicative.ofAdd
        ((ZMod.natCast_eq_zero_iff (2 * a) 2).mpr (dvd_mul_right 2 a))⟩
  apply quotient_fixed (3 * a) g
  · change thirdTurn ≠ 1 ∧ thirdTurn ≠ centralSign
    decide +kernel
  · change (cyclicRep (2 * (3 * a))
      (Multiplicative.ofAdd ((2 * a : ℕ) : ZMod (2 * (3 * a)))) : ℍ).re =
        (representation thirdTurn : ℍ).re
    rw [representation_thirdTurn_re, cyclicRep_re]
    change Real.cos (2 * Real.pi * (((2 * a : ℕ) : ZMod (2 * (3 * a))).val : ℝ) /
      ((2 * (3 * a) : ℕ) : ℝ)) = -1 / 2
    have ha : 0 < a := by have h := NeZero.pos (3 * a); omega
    have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring,
        Real.cos_two_mul, Real.cos_pi_div_three]
      norm_num
    rw [ZMod.val_natCast_of_lt (by omega : 2 * a < 2 * (3 * a)), ← hc]
    congr 1
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp

/-- A factor of three produces a noncentral third-turn sphere stabilizer. -/
theorem exists_octahedralLinkedAction_fixed_of_three_dvd (m : ℕ) [NeZero m] (hm : 3 ∣ m) :
    ∃ g : Effective m, g ≠ 1 ∧ ∃ x : S3, octahedralLinkedAction m g (x : E4) = x := by
  obtain ⟨a, rfl⟩ := hm
  exact fixed_third_parameter a

/-- The actual effective action is free exactly at odd half-orders prime to three. -/
theorem octahedralLinkedAction_free_iff (m : ℕ) [NeZero m] :
    (∀ g : Effective m, ∀ x : S3, octahedralLinkedAction m g (x : E4) = x → g = 1) ↔
      Odd m ∧ ¬ 3 ∣ m := by
  constructor
  · intro hfree
    constructor
    · by_contra hm
      obtain ⟨g, hg, x, hx⟩ := exists_octahedralLinkedAction_fixed_of_even m
        (Nat.not_odd_iff_even.mp hm)
      exact hg (hfree g x hx)
    · intro hm
      obtain ⟨g, hg, x, hx⟩ := exists_octahedralLinkedAction_fixed_of_three_dvd m hm
      exact hg (hfree g x hx)
  · rintro ⟨hm, h3⟩
    have hc3 : m.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have hc48 : m.Coprime 48 := by
      simpa using (hm.coprime_two_right.pow_right 4).mul_right hc3
    exact octahedralLinkedAction_free m hc48

end IndexTheory.SphericalCotangentDefect
