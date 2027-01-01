/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCubicLinkFamily

/-! # The sharp free-parameter criterion for the cubic-linked tetrahedral action -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CubicLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private theorem exists_half_character (z : Multiplicative (ZMod 3)) (hz : z ≠ 1) :
    ∃ q : BinaryTetrahedral.Group, BinaryTetrahedral.cubicCharacter q = z ∧
      (q.val : ℍ[ℚ]).re = 1 / 2 := by
  have h : ∀ z : Multiplicative (ZMod 3), z ≠ 1 →
      ∃ q : BinaryTetrahedral.Group, BinaryTetrahedral.cubicCharacter q = z ∧
        (q.val : ℍ[ℚ]).re = 1 / 2 := by decide +kernel
  exact h z hz

private theorem not_mem_centralKernel_of_re (m : ℕ) (g : subgroup m)
    (hp : (g.val.2.val : ℍ[ℚ]).re ≠ 1) (hn : (g.val.2.val : ℍ[ℚ]).re ≠ -1) :
    g ∉ centralKernel m := by
  rintro (rfl | rfl)
  · exact hp rfl
  · exact hn rfl

private theorem quotient_fixed_of_re (m : ℕ) [NeZero m] (g : subgroup m)
    (hg : g ∉ centralKernel m)
    (hre : (cyclicRep (6 * m) g.val.1 : ℍ).re =
      (BinaryTetrahedral.representation g.val.2 : ℍ).re) :
    ∃ a : Effective m, a ≠ 1 ∧ ∃ x : S3, tetrahedralCubicLinkAction m a (x : E4) = x := by
  obtain ⟨x, hx⟩ := (exists_quaternionTwoSidedAction_fixed_iff _ _).mpr hre
  refine ⟨QuotientGroup.mk g, ?_, x, hx⟩
  exact fun h => hg ((QuotientGroup.eq_one_iff g).mp h)

/-- Every positive even parameter has a nonidentity effective element fixing a sphere point. -/
theorem exists_tetrahedralCubicLinkAction_fixed_of_even (m : ℕ) [NeZero m] (hm : Even m) :
    ∃ a : Effective m, a ≠ 1 ∧ ∃ x : S3, tetrahedralCubicLinkAction m a (x : E4) = x := by
  obtain ⟨t, ht⟩ := hm
  have htpos : 0 < t := by have h := NeZero.pos m; omega
  subst m
  let q : BinaryTetrahedral.Group := ⟨BinaryTetrahedral.unit 2, ⟨2, rfl⟩⟩
  have hχ : BinaryTetrahedral.cubicCharacter q = 1 := by decide +kernel
  have hqr : (q.val : ℍ[ℚ]).re = 0 := rfl
  let g : subgroup (t + t) := ⟨(Multiplicative.ofAdd
    ((3 * t : ℕ) : ZMod (6 * (t + t))), q), by
      change Multiplicative.ofAdd (ZMod.castHom (by omega) (ZMod 3)
        ((3 * t : ℕ) : ZMod (6 * (t + t)))) = BinaryTetrahedral.cubicCharacter q
      rw [map_natCast, hχ]
      change Multiplicative.ofAdd ((3 * t : ℕ) : ZMod 3) = 1
      exact congrArg Multiplicative.ofAdd
        ((ZMod.natCast_eq_zero_iff (3 * t) 3).mpr (dvd_mul_right 3 t))⟩
  apply quotient_fixed_of_re (t + t) g
  · apply not_mem_centralKernel_of_re
    · change (q.val : ℍ[ℚ]).re ≠ 1
      rw [hqr]
      norm_num
    · change (q.val : ℍ[ℚ]).re ≠ -1
      rw [hqr]
      norm_num
  · change (cyclicRep (6 * (t + t)) (Multiplicative.ofAdd
      ((3 * t : ℕ) : ZMod (6 * (t + t)))) : ℍ).re = _
    rw [cyclicRep_re]
    change Real.cos (2 * Real.pi * (((3 * t : ℕ) : ZMod (6 * (t + t))).val : ℝ) /
      ((6 * (t + t) : ℕ) : ℝ)) = (BinaryTetrahedral.representation q : ℍ).re
    rw [ZMod.val_natCast_of_lt (by omega : 3 * t < 6 * (t + t))]
    have hq : (BinaryTetrahedral.representation q : ℍ).re = 0 := by
      change ((q.val : ℍ[ℚ]).re : ℝ) = 0
      rw [hqr, Rat.cast_zero]
    change Real.cos _ = (BinaryTetrahedral.representation q : ℍ).re
    rw [hq, ← Real.cos_pi_div_two]
    congr 1
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htpos)
    push_cast
    field_simp
    ring

/-- A parameter not divisible by three has a noncentral half-unit stabilizer. -/
theorem exists_tetrahedralCubicLinkAction_fixed_of_not_three_dvd (m : ℕ) [NeZero m]
    (hm : ¬ 3 ∣ m) :
    ∃ a : Effective m, a ≠ 1 ∧ ∃ x : S3, tetrahedralCubicLinkAction m a (x : E4) = x := by
  have hz : Multiplicative.ofAdd (m : ZMod 3) ≠ 1 := by
    intro h
    apply hm
    apply (ZMod.natCast_eq_zero_iff m 3).mp
    exact congrArg Multiplicative.toAdd h
  obtain ⟨q, hχ, hqr⟩ := exists_half_character (Multiplicative.ofAdd (m : ZMod 3)) hz
  let g : subgroup m := ⟨(Multiplicative.ofAdd (m : ZMod (6 * m)), q), by
    change Multiplicative.ofAdd (ZMod.castHom (by omega) (ZMod 3)
      (m : ZMod (6 * m))) = BinaryTetrahedral.cubicCharacter q
    rw [map_natCast, hχ]⟩
  apply quotient_fixed_of_re m g
  · apply not_mem_centralKernel_of_re
    · change (q.val : ℍ[ℚ]).re ≠ 1
      rw [hqr]
      norm_num
    · change (q.val : ℍ[ℚ]).re ≠ -1
      rw [hqr]
      norm_num
  · change (cyclicRep (6 * m) (Multiplicative.ofAdd (m : ZMod (6 * m))) : ℍ).re = _
    rw [cyclicRep_re]
    change Real.cos (2 * Real.pi * ((m : ZMod (6 * m)).val : ℝ) /
      ((6 * m : ℕ) : ℝ)) = (BinaryTetrahedral.representation q : ℍ).re
    rw [ZMod.val_natCast_of_lt (by have h := NeZero.pos m; omega : m < 6 * m)]
    have hq : (BinaryTetrahedral.representation q : ℍ).re = 1 / 2 := by
      change ((q.val : ℍ[ℚ]).re : ℝ) = 1 / 2
      rw [hqr]
      norm_num
    change Real.cos _ = (BinaryTetrahedral.representation q : ℍ).re
    rw [hq, ← Real.cos_pi_div_three]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp
    ring

/-- The actual diagonal quotient is free precisely at the positive odd multiples of three. -/
theorem tetrahedralCubicLinkAction_free_iff (m : ℕ) [NeZero m] :
    (∀ a : Effective m, ∀ x : S3, tetrahedralCubicLinkAction m a (x : E4) = x → a = 1) ↔
      Odd m ∧ 3 ∣ m := by
  constructor
  · intro hfree
    constructor
    · by_contra h
      have he : Even m := Nat.not_odd_iff_even.mp h
      obtain ⟨a, ha, x, hx⟩ := exists_tetrahedralCubicLinkAction_fixed_of_even m he
      exact ha (hfree a x hx)
    · by_contra h
      obtain ⟨a, ha, x, hx⟩ := exists_tetrahedralCubicLinkAction_fixed_of_not_three_dvd m h
      exact ha (hfree a x hx)
  · rintro ⟨ho, h3⟩
    exact tetrahedralCubicLinkAction_free m ho h3

end IndexTheory.SphericalCotangentDefect
