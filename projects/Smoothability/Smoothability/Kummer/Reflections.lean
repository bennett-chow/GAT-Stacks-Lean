/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RegularCovering

/-! # Reflections generate every fibre of the actual regular covering -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

theorem singularVector_projection_fixed (c : singularVectorSet) :
    -torusProjection c.1 = torusProjection c.1 := by
  obtain ⟨i, hi⟩ := c.property
  rw [← hi]
  exact torusFixedPoint_fixed i

theorem singularVector_projection_two_nsmul (c : singularVectorSet) :
    2 • torusProjection c.1 = 0 := by
  rw [two_nsmul]
  nth_rw 1 [← singularVector_projection_fixed c]
  exact neg_add_cancel _

theorem torusProjection_reflection (c : singularVectorSet) (z : ℂ × ℂ) :
    torusProjection (2 • c.1 - z) = -torusProjection z := by
  rw [map_sub, map_nsmul, singularVector_projection_two_nsmul, zero_sub]

/-- Reflection about an actual lift of a singular point preserves the original punctures. -/
@[expose] def vectorReflection (c : singularVectorSet) :
    PuncturedVectorSpace ≃ₜ PuncturedVectorSpace where
  toFun z := ⟨2 • c.1 - z.1, by
    rintro ⟨i, hi⟩
    apply z.property
    refine ⟨i, ?_⟩
    rw [torusProjection_reflection] at hi
    have hn := congrArg Neg.neg hi
    simpa only [torusFixedPoint_fixed, neg_neg] using hn⟩
  invFun z := ⟨2 • c.1 - z.1, by
    rintro ⟨i, hi⟩
    apply z.property
    refine ⟨i, ?_⟩
    rw [torusProjection_reflection] at hi
    have hn := congrArg Neg.neg hi
    simpa only [torusFixedPoint_fixed, neg_neg] using hn⟩
  left_inv z := by apply Subtype.ext; dsimp; abel
  right_inv z := by apply Subtype.ext; dsimp; abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Every reflection is a deck transformation of the original regular covering. -/
@[simp]
theorem regularVectorProjection_reflection (c : singularVectorSet) (z : PuncturedVectorSpace) :
    regularVectorProjection (vectorReflection c z) = regularVectorProjection z := by
  apply freeTorusQuotientInclusion_injective
  change torusQuotientMk (torusProjection (2 • c.1 - z.1)) = torusQuotientMk (torusProjection z.1)
  rw [torusProjection_reflection]
  exact (torusQuotientMk_eq_iff _ _).mpr (Or.inr rfl)

/-- Opposite torus projections are joined by one reflection about an actual singular lift. -/
theorem exists_reflection_of_opposite_projection (z w : PuncturedVectorSpace)
    (h : torusProjection z.1 = -torusProjection w.1) :
    ∃ c : singularVectorSet, vectorReflection c z = w := by
  let c : ℂ × ℂ := (1 / 2 : ℂ) • (z.1 + w.1)
  have htwo : 2 • c = z.1 + w.1 := by
    rw [two_nsmul]
    dsimp [c]
    rw [← add_smul]
    norm_num
  have hproj : torusProjection c + torusProjection c = 0 := by
    rw [← two_nsmul, ← map_nsmul, htwo, map_add, h, neg_add_cancel]
  have hfixed : -torusProjection c = torusProjection c := by
    calc
      -torusProjection c = -torusProjection c + 0 := (add_zero _).symm
      _ = -torusProjection c + (torusProjection c + torusProjection c) := by rw [hproj]
      _ = torusProjection c := by abel
  have hc : c ∈ singularVectorSet := exists_torusFixedPoint _ hfixed
  refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
  change 2 • c - z.1 = w.1
  rw [htwo]
  abel

/-- Any two points of one actual covering fibre differ by at most two reflections.
This supplies the nonabelian generation step without an abstract deck-group presentation. -/
theorem covering_fibre_generated_by_reflections (z w : PuncturedVectorSpace)
    (h : regularVectorProjection z = regularVectorProjection w) :
    (∃ c : singularVectorSet, vectorReflection c z = w) ∨
      ∃ c d : singularVectorSet, vectorReflection d (vectorReflection c z) = w := by
  have he := congrArg freeTorusQuotientInclusion h
  change torusQuotientMk (torusProjection z.1) = torusQuotientMk (torusProjection w.1) at he
  rcases (torusQuotientMk_eq_iff _ _).mp he with he | he
  · let c : singularVectorSet := ⟨0, by
      change torusProjection 0 ∈ range torusFixedPoint
      rw [map_zero]
      exact exists_torusFixedPoint 0 neg_zero⟩
    right
    refine ⟨c, ?_⟩
    apply exists_reflection_of_opposite_projection
    change torusProjection (2 • c.1 - z.1) = -torusProjection w.1
    rw [torusProjection_reflection, he]
  · exact Or.inl (exists_reflection_of_opposite_projection z w he)

end Smoothability.Kummer
