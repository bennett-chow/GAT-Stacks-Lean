/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.SetTheory.Cardinal.Finite

/-! # The actual orthogonal group in dimension at most one

Every real linear isometry is the identity or negation. Consequently the
entire orthogonal group is finite of order at most two, including dimension
zero. This supplies a finite smooth coframe reduction without curvature bounds.
-/

noncomputable section
namespace LinearIsometryEquiv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A real linear isometry in dimension at most one is identity or negation. -/
theorem eq_refl_or_eq_neg_of_finrank_le_one (C : E ≃ₗᵢ[ℝ] E)
    (hdim : Module.finrank ℝ E ≤ 1) : C = refl ℝ E ∨ C = neg ℝ := by
  obtain ⟨b, hb⟩ := finrank_le_one_iff.mp hdim
  by_cases hb0 : b = 0
  · left
    ext v
    obtain ⟨a, rfl⟩ := hb v
    simp only [hb0, smul_zero, map_zero]
  · obtain ⟨a, ha⟩ := hb (C b)
    have hn : |a| = 1 := by
      have hh := C.norm_map b
      rw [← ha, norm_smul, Real.norm_eq_abs] at hh
      exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hb0) (hh.trans (one_mul ‖b‖).symm))
    have ha1 : a = 1 ∨ a = -1 := by
      rcases le_total 0 a with h | h
      · left
        simpa only [abs_of_nonneg h] using hn
      · right
        rw [abs_of_nonpos h] at hn
        linarith
    rcases ha1 with rfl | rfl
    · left
      ext v
      obtain ⟨r, rfl⟩ := hb v
      rw [map_smul, ← ha, one_smul]
      rfl
    · right
      ext v
      obtain ⟨r, rfl⟩ := hb v
      rw [map_smul, ← ha]
      simp

/-- The entire actual orthogonal group is finite in dimension at most one. -/
theorem finite_of_finrank_le_one (hdim : Module.finrank ℝ E ≤ 1) :
    Finite (E ≃ₗᵢ[ℝ] E) := by
  let f : Bool → (E ≃ₗᵢ[ℝ] E) := fun b => if b then neg ℝ else refl ℝ E
  have hf : Function.Surjective f := by
    intro C
    rcases C.eq_refl_or_eq_neg_of_finrank_le_one hdim with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  exact Finite.of_surjective f hf

/-- The actual orthogonal group has at most two elements in dimension at most one. -/
theorem natCard_le_two_of_finrank_le_one (hdim : Module.finrank ℝ E ≤ 1) :
    Nat.card (E ≃ₗᵢ[ℝ] E) ≤ 2 := by
  let f : Bool → (E ≃ₗᵢ[ℝ] E) := fun b => if b then neg ℝ else refl ℝ E
  have hf : Function.Surjective f := by
    intro C
    rcases C.eq_refl_or_eq_neg_of_finrank_le_one hdim with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  simpa using Nat.card_le_card_of_surjective f hf

end LinearIsometryEquiv
