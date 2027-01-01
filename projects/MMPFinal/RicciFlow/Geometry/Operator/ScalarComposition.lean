/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Directional derivatives of linear and scalar compositions

These chain rules keep the actual manifold differential and the canonical
tangent-space identification. Scalar compositions may take values in any
real normed vector space, including the complex plane.
-/

noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- Continuous linear maps commute with actual manifold directional derivatives. -/
theorem mvfderiv_clm_comp_apply
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x v = L (mvfderiv I f x v) := by
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ, F)) (I' := I)
    (f := f) (g := L) x L.differentiableAt.mdifferentiableAt hf v
  rw [mvfderiv_eq_fderiv, L.fderiv] at h
  exact h

/-- Compose an actual one-variable derivative with a manifold scalar coordinate. -/
theorem mvfderiv_scalar_comp_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {u : M → ℝ} {x : M} {c : F}
    (hf : HasDerivAt f c (u x)) (hu : MDifferentiableAt I 𝓘(ℝ) u x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => f (u y)) x v = (mvfderiv I u x v) • c := by
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ)) (I' := I)
    (f := u) (g := f) x hf.differentiableAt.mdifferentiableAt hu v
  rw [mvfderiv_eq_fderiv, hf.hasFDerivAt.fderiv] at h
  exact h
end DifferentialGeometry.Geometry.Operator
