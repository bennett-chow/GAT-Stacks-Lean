/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoordinateInvariantFrame
import RicciFlow.Geometry.LieGroup.ProductDifferential
import DifferentialGeometry.Bundle.TangentSpace

/-! # Actual coordinate differentials and invariant ODEs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The ordinary derivative in actual global coordinates is the coordinate
invariant frame composed with the actual logarithmic differential. -/
theorem hasFDerivAt_coordinates (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G)
    {f : P → G} {x : P} (hf : MDifferentiableAt 𝓘(ℝ, P) I f x) :
    HasFDerivAt (fun y => c.symm (f y))
      ((coordinateInvariantFrame c (c.symm (f x))).comp
        (show P →L[ℝ] E from leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x)) x := by
  have hd := (c.symm.contMDiff.mdifferentiableAt (by simp) (x := f x)).hasMFDerivAt.comp x
    hf.hasMFDerivAt
  apply (DifferentialGeometry.HasMFDerivAt.hasFDerivAt_model hd).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv I 𝓘(ℝ, Q) c.symm (f x) (mfderiv 𝓘(ℝ, P) I f x v) =
    coordinateInvariantFrame c (c.symm (f x))
      (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v)
  rw [coordinateInvariantFrame_apply, c.apply_symm_apply,
    leftTranslate_leftTrivializedDifferential]

/-- An actual invariant group ODE becomes the actual coordinate ODE with the
previously constructed frame. No coordinate equation is assumed. -/
theorem hasDerivAt_coordinates_of_invariant_ode
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) {γ : ℝ → G} {t : ℝ} (b : E)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from b) (γ t)))) :
    HasDerivAt (fun s => c.symm (γ s)) (coordinateInvariantFrame c (c.symm (γ t)) b) t := by
  have hd := (c.symm.contMDiff.mdifferentiableAt (by simp) (x := γ t)).hasMFDerivAt.comp t hγ
  have hc := (DifferentialGeometry.HasMFDerivAt.hasFDerivAt_model hd).hasDerivAt
  convert hc using 1
  · rfl
  · simp only [tangentLinearMapToModel_apply,
      tangentSpaceModelContinuousLinearEquiv_symm_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
    rw [coordinateInvariantFrame_apply, c.apply_symm_apply]
    change mfderiv I 𝓘(ℝ, Q) c.symm (γ t)
      (mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from b) (γ t)) =
      mfderiv I 𝓘(ℝ, Q) c.symm (γ t)
        ((1 : ℝ) • mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from b) (γ t))
    rw [one_smul]

end LieGroup
