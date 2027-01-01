/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # The actual smooth-form pullback equivalence of a diffeomorphism -/

noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

private theorem pullback_inverse (Φ : M ≃ₘ⟮I, J⟯ N) {k : ℕ}
    (α : DifferentialForm I M k) :
    pullback Φ Φ.contMDiff (pullback Φ.symm Φ.symm.contMDiff α) = α := by
  rw [← pullback_comp]
  have he : (Φ.symm : N → M) ∘ Φ = id := funext Φ.symm_apply_apply
  simp only [he, pullback_id]

/-- The actual form pullback and inverse-diffeomorphism pullback are inverse
linear maps, with both canonical formulas exposed below. -/
def pullbackLinearEquiv (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    DifferentialForm J N k ≃ₗ[ℝ] DifferentialForm I M k :=
  { pullbackLinearMap Φ Φ.contMDiff k with
    invFun := pullback Φ.symm Φ.symm.contMDiff
    left_inv α := pullback_inverse Φ.symm α
    right_inv α := pullback_inverse Φ α }

theorem pullbackLinearEquiv_apply (Φ : M ≃ₘ⟮I, J⟯ N) {k : ℕ}
    (α : DifferentialForm J N k) :
    pullbackLinearEquiv Φ k α = pullback Φ Φ.contMDiff α := rfl

theorem pullbackLinearEquiv_symm_apply (Φ : M ≃ₘ⟮I, J⟯ N) {k : ℕ}
    (α : DifferentialForm I M k) :
    (pullbackLinearEquiv Φ k).symm α = pullback Φ.symm Φ.symm.contMDiff α := rfl

end DifferentialGeometry.DifferentialForm
