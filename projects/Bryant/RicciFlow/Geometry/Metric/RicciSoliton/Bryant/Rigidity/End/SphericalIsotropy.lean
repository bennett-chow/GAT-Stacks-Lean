/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Rotations fixing a point of a round sphere

Two equal-length tangent vectors at the same point of a round sphere differ by a
rotation fixing that point in ambient dimension at least three. The argument uses a pair
of hyperplane reflections. The determinant computation is part of the conclusion.
-/

open Module Submodule
open scoped InnerProductSpace

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem finrank_line_le_one (v : E) : finrank ℝ (ℝ ∙ v) ≤ 1 :=
  finrank_span_le_card ({v} : Set E)

/-- Transitivity of orientation-preserving rotations fixing a specified radial vector,
on vectors of the same length orthogonal to that radial vector. -/
theorem exists_rotation_fixing_of_norm_eq (hdim : 3 ≤ finrank ℝ E) (θ u v : E)
    (hu : inner ℝ θ u = 0) (hv : inner ℝ θ v = 0) (hnorm : ‖u‖ = ‖v‖) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, Q θ = θ ∧ Q u = v ∧ Q.toLinearEquiv.det = 1 := by
  classical
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ E, rfl, huv, by simp⟩
  let P : Submodule ℝ E := ℝ ∙ θ ⊔ ℝ ∙ v
  have hP : finrank ℝ P ≤ 2 :=
    (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add
      (finrank_line_le_one θ) (finrank_line_le_one v))
  have hdimP := P.finrank_add_finrank_orthogonal
  obtain ⟨w, hw⟩ := (finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Pᗮ)).mp (by omega)
  have hw' : (w : E) ≠ 0 := fun h => hw (Subtype.ext h)
  have hθP : θ ∈ P := le_sup_left (α := Submodule ℝ E) (mem_span_singleton_self θ)
  have hvP : v ∈ P := le_sup_right (α := Submodule ℝ E) (mem_span_singleton_self v)
  let U := (ℝ ∙ (u - v))ᗮ
  let W := (ℝ ∙ (w : E))ᗮ
  have hUθ : U.reflection θ = θ := by
    apply reflection_mem_subspace_eq_self
    apply mem_orthogonal_singleton_iff_inner_left.mpr
    simp [inner_sub_right, hu, hv]
  have hWθ : W.reflection θ = θ := by
    apply reflection_mem_subspace_eq_self
    exact mem_orthogonal_singleton_iff_inner_left.mpr (inner_right_of_mem_orthogonal hθP w.2)
  have hWv : W.reflection v = v := by
    apply reflection_mem_subspace_eq_self
    exact mem_orthogonal_singleton_iff_inner_left.mpr (inner_right_of_mem_orthogonal hvP w.2)
  refine ⟨U.reflection.trans W.reflection, ?_, ?_, ?_⟩
  · exact (congrArg W.reflection hUθ).trans hWθ
  · exact (congrArg W.reflection (reflection_sub hnorm)).trans hWv
  · change (U.reflection.toLinearEquiv.trans W.reflection.toLinearEquiv).det = 1
    rw [LinearEquiv.det_trans]
    rw [linearEquiv_det_reflection, linearEquiv_det_reflection]
    have hWr : finrank ℝ Wᗮ = 1 := by
      rw [show Wᗮ = ℝ ∙ (w : E) from (ℝ ∙ (w : E)).orthogonal_orthogonal]
      exact finrank_span_singleton hw'
    have hUr : finrank ℝ Uᗮ = 1 := by
      rw [show Uᗮ = ℝ ∙ (u - v) from (ℝ ∙ (u - v)).orthogonal_orthogonal]
      exact finrank_span_singleton (sub_ne_zero.mpr huv)
    simp [hWr, hUr]

end BryantBlueprint
