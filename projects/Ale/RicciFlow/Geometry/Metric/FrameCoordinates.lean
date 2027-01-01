/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth fixed-space coordinates of an actual frame

A smooth frame on a vector-space base gives a smooth ordinary operator field
of inverse frame coordinates. The inverse is that of the actual frame.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Smoothness of the actual inverse frame in fixed vector-space coordinates. -/
theorem contDiff_frame_inverse_coordinates
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    {n : ℕ∞ω}
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent n
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E))) :
    ContDiff ℝ n (fun x => (e x).symm.toContinuousLinearMap.comp
      (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap) := by
  let F (x : E) : E ≃L[ℝ] E := (e x).trans (NormedSpace.fromTangentSpace x)
  have hF : ContDiff ℝ n (fun x => (F x).toContinuousLinearMap) := by
    apply contDiff_clm_apply_iff.mpr
    intro w
    exact contMDiff_vectorSpace_iff_contDiff.mp (he w)
  rw [contDiff_iff_contDiffAt]
  intro x
  have hh := (contDiffAt_map_inverse (F x)).comp x hF.contDiffAt
  have heq : (fun y => ContinuousLinearMap.inverse (F y).toContinuousLinearMap) =
      fun y => (e y).symm.toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap := by
    funext y
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  simpa only [Function.comp_def, heq] using hh

end DifferentialGeometry.Geometry.Riemannian
