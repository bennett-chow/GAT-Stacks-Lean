/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Bilinear forms invariant under the full orthogonal group

The full, concrete orthogonal action forces a real bilinear form to be a scalar
multiple of the ambient inner product. Symmetry, finite dimension, completeness,
and a nonzero dimension are not extra hypotheses.
-/

noncomputable section
open scoped InnerProductSpace

namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real continuous bilinear form invariant under every ambient orthogonal
transformation is a scalar multiple of the ambient inner product. -/
theorem exists_eq_mul_inner_of_orthogonal_invariant
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ A : E ≃ₗᵢ[ℝ] E, ∀ v w, B (A v) (A w) = B v w) :
    ∃ c : ℝ, ∀ v w, B v w = c * inner ℝ v w := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨0, fun v w => ?_⟩
    simp [Subsingleton.elim v 0]
  | inr h =>
    obtain ⟨u, hu⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
    have hd (v : E) : B v v = B u u * ‖v‖ ^ 2 := by
      let A := Submodule.reflection (ℝ ∙ (v - ‖v‖ • u))ᗮ
      have hnorm : ‖v‖ = ‖‖v‖ • u‖ := by simp [norm_smul, hu]
      have hAv : A v = ‖v‖ • u := Submodule.reflection_sub hnorm
      have hh := hB A v v
      rw [hAv] at hh
      simp only [map_smul, smul_apply, smul_eq_mul] at hh
      nlinarith [hh]
    refine ⟨B u u, fun v w => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    let A := Submodule.reflection (ℝ ∙ v)
    have hAv : A v = v :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)
    have hh := hB A v w
    rw [hAv, Submodule.reflection_singleton_apply] at hh
    simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul] at hh
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at hh
    rw [hd] at hh
    have hc : (inner ℝ v w / ‖v‖ ^ 2) * (B u u * ‖v‖ ^ 2) =
        B u u * inner ℝ v w := by field_simp
    rw [hc] at hh
    linarith

end ContinuousLinearMap
