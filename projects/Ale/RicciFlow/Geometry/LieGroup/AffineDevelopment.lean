/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.TrivializedDifferentialHom
import RicciFlow.Geometry.LieGroup.DevelopmentUniqueManifold

/-! # Actual affine equivariance of a development

The transformation law for the original one-form forces the actual development
map to intertwine a source symmetry and an affine map of its target. The
translation is fixed by a basepoint; it is not supplied as an extra hypothesis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [PreconnectedSpace N]

/-- A one-form transformation law gives actual affine equivariance, without
requiring the developing map to be globally bijective or its metric complete. -/
theorem development_affine_equivariance (F : N → G) (hF : MDifferentiable J I F)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (hd : ∀ x, leftTrivializedDifferential (I := I) (J := J) F x = omega x)
    (γ : N → N) (hγ : MDifferentiable J J γ)
    (φ : G →* G) (hφ : ContMDiff I I ∞ φ)
    (htransform : ∀ x, (omega (γ x)).comp (mfderiv J J γ x) =
      (homTangentMap (I := I) (I' := I) φ).comp (omega x)) (p x : N) :
    F (γ x) = (F (γ p) * (φ (F p))⁻¹) * φ (F x) := by
  apply eq_left_mul_of_leftTrivializedDifferential_eq_on_manifold
    (hF.comp hγ) ((hφ.mdifferentiable (by simp)).comp hF) _ p x
  intro y
  rw [leftTrivializedDifferential_comp (hF (γ y)) (hγ y),
    leftTrivializedDifferential_hom_comp φ hφ (hF y), hd (γ y), hd y]
  exact htransform y

end LieGroup
