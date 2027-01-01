/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted description of Hermitian norms on complex lines.
-/
import CartierMetric

/-! # Specifying a Hermitian norm by its square

In dimension one, positivity off zero and homogeneity of degree two
with respect to complex scalars suffice. Every value is forced by the
value on a single generator. No ambient norm on the line is used.
-/

noncomputable section
namespace MMPCheck.Projective

variable {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- The square of a norm on a complex line, in intrinsic coordinates. -/
def LineNorm (L : Type*) [AddCommGroup L] [Module ℂ L] :=
  {h : L → ℝ // (∀ v, v ≠ 0 → 0 < h v) ∧ ∀ (a : ℂ) v, h (a • v) = ‖a‖ ^ 2 * h v}

/-- In any basis the squared norm is a positive multiple of the usual
Hermitian square of the coefficient. -/
theorem line_norm_in_basis (h : LineNorm L) (b : ℂ ≃ₗ[ℂ] L) :
    0 < h.val (b 1) ∧ ∀ v, h.val v = ‖b.symm v‖ ^ 2 * h.val (b 1) := by
  refine ⟨h.property.1 _ (by simp), ?_⟩
  intro v
  have hv := h.property.2 (b.symm v) (b 1)
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply] at hv
  exact hv

/-- Every positive weight at a generator defines exactly one squared norm. -/
theorem line_norm_of_weight (b : ℂ ≃ₗ[ℂ] L) (H : ℝ) (hH : 0 < H) :
    ∃! h : LineNorm L, h.val (b 1) = H := by
  let h : LineNorm L := ⟨fun v => ‖b.symm v‖ ^ 2 * H,
    (fun v hv => mul_pos (pow_pos (norm_pos_iff.mpr (by
      simpa using b.symm.injective.ne hv)) _) hH),
    by
      intro a v
      dsimp only
      rw [map_smul, smul_eq_mul, norm_mul, mul_pow, mul_assoc]⟩
  refine ⟨h, by simp [h], ?_⟩
  intro g hg
  apply Subtype.ext
  funext v
  rw [(line_norm_in_basis g b).2, hg]

end MMPCheck.Projective
end
