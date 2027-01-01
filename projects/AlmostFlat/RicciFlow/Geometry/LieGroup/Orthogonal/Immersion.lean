/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.LieGroup.Orthogonal.LieAlgebra
import RicciFlow.Geometry.LieGroup.InvariantTangent

/-! # The orthogonal Lie group immerses into its endomorphism space

The actual differential at the identity is the pinned Cayley tangent map,
including its factor of `-2`. Differentiating left multiplication transports
this differential to every point and proves injectivity everywhere.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff

namespace LinearIsometryEquiv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion differential on an actual invariant vector equals composition
with the isometry and the actual Lie-algebra identification. -/
theorem mfderiv_toCLM_mulInvariantVectorField (g : E ≃ₗᵢ[ℝ] E)
    (v : GroupLieAlgebra 𝓘(ℝ, skewAdjoint.submodule ℝ (E →L[ℝ] E)) (E ≃ₗᵢ[ℝ] E)) :
    mfderiv 𝓘(ℝ, skewAdjoint.submodule ℝ (E →L[ℝ] E)) 𝓘(ℝ, E →L[ℝ] E)
      (fun h : E ≃ₗᵢ[ℝ] E => (h : E →L[ℝ] E)) g (mulInvariantVectorField v g) =
      (g : E →L[ℝ] E).comp (groupLieAlgebraEquiv v : E →L[ℝ] E) := by
  let O := 𝓘(ℝ, skewAdjoint.submodule ℝ (E →L[ℝ] E))
  let incl : (E ≃ₗᵢ[ℝ] E) → (E →L[ℝ] E) := fun h => h
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E E E (g : E →L[ℝ] E)
  have hi : HasMFDerivAt O 𝓘(ℝ, E →L[ℝ] E) incl (g * 1)
      (mfderiv O 𝓘(ℝ, E →L[ℝ] E) incl g) := by
    rw [mul_one]
    exact ((contMDiff_toContinuousLinearMap (E := E) (n := ∞)).mdifferentiableAt
      (x := g) (by simp)).hasMFDerivAt
  have hg := (contMDiff_mul_left (I := O) (n := ∞) (a := g)).mdifferentiableAt
    (x := 1) (by simp) |>.hasMFDerivAt
  have hA := hi.comp 1 hg
  have hB := L.hasFDerivAt.hasMFDerivAt.comp 1
    (hasMFDerivAt_toContinuousLinearMap_one (E := E))
  have heq : incl ∘ (fun h : E ≃ₗᵢ[ℝ] E => g * h) =
      L ∘ (fun h : E ≃ₗᵢ[ℝ] E => (h : E →L[ℝ] E)) := rfl
  rw [heq] at hA
  have he := congrArg (fun T => T v) (hA.mfderiv.symm.trans hB.mfderiv)
  exact he

/-- The inclusion into continuous linear endomorphisms has injective actual
manifold differential at every isometry. -/
theorem injective_mfderiv_toCLM (g : E ≃ₗᵢ[ℝ] E) :
    Function.Injective (mfderiv
      𝓘(ℝ, skewAdjoint.submodule ℝ (E →L[ℝ] E)) 𝓘(ℝ, E →L[ℝ] E)
      (fun h : E ≃ₗᵢ[ℝ] E => (h : E →L[ℝ] E)) g) := by
  intro v w h
  obtain ⟨v₀, rfl⟩ := (LieGroup.leftTranslateTangentEquiv g).surjective v
  obtain ⟨w₀, rfl⟩ := (LieGroup.leftTranslateTangentEquiv g).surjective w
  simp only [LieGroup.leftTranslateTangentEquiv_apply,
    mfderiv_toCLM_mulInvariantVectorField] at h
  have he : (groupLieAlgebraEquiv v₀ : E →L[ℝ] E) =
      (groupLieAlgebraEquiv w₀ : E →L[ℝ] E) := by
    ext x
    exact g.injective (congrArg (fun A : E →L[ℝ] E => A x) h)
  have hvw : v₀ = w₀ := groupLieAlgebraEquiv.injective (Subtype.ext he)
  rw [hvw]

end LinearIsometryEquiv
