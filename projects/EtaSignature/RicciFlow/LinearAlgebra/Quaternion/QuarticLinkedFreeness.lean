/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.QuarticLinkedAction
import RicciFlow.LinearAlgebra.Quaternion.ParityLinkedFreeness

/-! # Sharp sphere freeness for both quartic-linked presentations -/

namespace IndexTheory.SphericalCotangentDefect

open QuaternionGroup.QuarticLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (m n : ℕ) [NeZero m] [NeZero n] (hn : Odd n) (u : (ZMod 4)ˣ)

/-- An odd left parameter always has a nonidentity off-circle sphere stabilizer,
for either gluing unit, even after removing the full actual kernel. -/
theorem exists_quarticLinkedAction_fixed_of_odd (hm : Odd m) :
    ∃ a : Effective m n hn u, a ≠ 1 ∧
      ∃ x : S3, quarticLinkedAction m n hn u a (x : E4) = x := by
  have ht : QuaternionGroup.ParityLink.circleParity m
      (Multiplicative.ofAdd (m : ZMod (4 * m))) = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (ZMod.castHom (by omega) (ZMod 2)
      (m : ZMod (4 * m))) = Multiplicative.ofAdd 1
    rw [map_natCast]
    exact congrArg Multiplicative.ofAdd hm.natCast_zmod_two
  obtain ⟨j, hj⟩ := exists_off_mem m n hn u _ ht
  let g : subgroup m n hn u :=
    ⟨(Multiplicative.ofAdd (m : ZMod (4 * m)), QuaternionGroup.xa j), hj⟩
  have hg : g ∉ centralKernel m n hn u := by
    rw [mem_centralKernel_iff]
    rintro (h | h)
    all_goals
      have hq := congrArg Prod.snd h
      cases hq
  have hre : (cyclicRep (4 * m) g.val.1 : ℍ).re =
      (binaryDihedralRep n g.val.2 : ℍ).re := by
    change (cyclicRep (4 * m) (Multiplicative.ofAdd (m : ZMod (4 * m))) : ℍ).re =
      (binaryDihedralRep n (QuaternionGroup.xa j) : ℍ).re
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
  obtain ⟨x, hx⟩ := (exists_quaternionTwoSidedAction_fixed_iff _ _).mpr hre
  exact ⟨QuotientGroup.mk g, fun h => hg ((QuotientGroup.eq_one_iff g).mp h), x, hx⟩

/-- Every shared-factor parameter pair has an actual nonidentity stabilizer.
For even parameters it is transported by the explicit same-matrix equivalence. -/
theorem exists_quarticLinkedAction_fixed_of_not_coprime (hcop : ¬ m.Coprime n) :
    ∃ a : Effective m n hn u, a ≠ 1 ∧
      ∃ x : S3, quarticLinkedAction m n hn u a (x : E4) = x := by
  by_cases hm : Even m
  · obtain ⟨a, ha, x, hx⟩ := exists_parityLinkedAction_fixed_of_not_coprime m n hcop
    refine ⟨(evenEquiv m n hm hn u).symm a, ?_, x, ?_⟩
    · intro h
      apply ha
      have he := congrArg (evenEquiv m n hm hn u) h
      simpa only [MulEquiv.apply_symm_apply, map_one] using he
    · rw [quarticLinkedAction_evenEquiv_symm]
      exact hx
  · exact exists_quarticLinkedAction_fixed_of_odd m n hn u (Nat.not_even_iff_odd.mp hm)

/-- The actual effective quartic-linked action is free on the unit three-sphere. -/
theorem quarticLinkedAction_free (hm : Even m) (hcop : (4 * m).Coprime n)
    (g : Effective m n hn u) (x : S3)
    (hfix : quarticLinkedAction m n hn u g (x : E4) = x) : g = 1 := by
  apply (evenEquiv m n hm hn u).injective
  rw [map_one]
  apply parityLinkedAction_free m n hm hcop _ x
  rw [quarticLinkedAction_eq_comp m n hn u hm] at hfix
  exact hfix

/-- Sharp freeness for both gluings, including the odd-kernel and shared-factor failures. -/
theorem quarticLinkedAction_free_iff :
    (∀ a : Effective m n hn u, ∀ x : S3,
      quarticLinkedAction m n hn u a (x : E4) = x → a = 1) ↔
      Even m ∧ m.Coprime n := by
  constructor
  · intro hfree
    constructor
    · by_contra h
      obtain ⟨a, ha, x, hx⟩ := exists_quarticLinkedAction_fixed_of_odd m n hn u
        (Nat.not_even_iff_odd.mp h)
      exact ha (hfree a x hx)
    · by_contra h
      obtain ⟨a, ha, x, hx⟩ := exists_quarticLinkedAction_fixed_of_not_coprime m n hn u h
      exact ha (hfree a x hx)
  · rintro ⟨hm, hcop⟩
    have h2 : Nat.Coprime 2 n := hcop.of_dvd_left (even_iff_two_dvd.mp hm)
    have h4 : Nat.Coprime 4 n := by simpa using h2.mul_left h2
    exact quarticLinkedAction_free m n hn u hm (h4.mul_left hcop)

end IndexTheory.SphericalCotangentDefect
