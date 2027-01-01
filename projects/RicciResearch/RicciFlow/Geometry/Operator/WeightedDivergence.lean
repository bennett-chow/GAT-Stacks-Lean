/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PositiveWeightedLaplacian

/-! # The positive weighted Laplacian in divergence form -/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- Multiplication by the exponential weight gives the weighted divergence rule. -/
theorem divergence_exp_neg_smul (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceG g (smoothSmul (fun y => Real.exp (-f y))
      (Real.contDiff_exp.contMDiff.comp f.contMDiff.neg) X) x =
      Real.exp (-f x) * (divergenceG g X x - g.inner x (X x) (gradFun g f x)) := by
  rw [divergence_g_smoothSmul]
  have he : tangentSectionAction X (fun y => Real.exp (-f y)) x =
      -Real.exp (-f x) * tangentSectionAction X f x := by
    have h := mfderiv_exp_neg_toLinearMap
      (f.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (X x)) h
  rw [he, tangentSectionAction_eq_inner_grad_g g f X x, grad_g_apply]
  ring

/-- The weighted gradient flux has divergence equal to minus density times `L`. -/
theorem divergence_exp_neg_grad (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) (x : M) :
    divergenceG g (smoothSmul (fun y => Real.exp (-f y))
      (Real.contDiff_exp.contMDiff.comp f.contMDiff.neg) (gradG g u)) x =
      -Real.exp (-f x) * positiveWeightedLaplacian g f u x := by
  rw [divergence_exp_neg_smul, ← Δ_g_def, grad_g_apply, g.symm x]
  simp only [positiveWeightedLaplacian, weightedLaplacian_apply]
  ring

/-- The nonnegative operator is precisely `-exp(f) div(exp(-f) grad u)`. -/
theorem positiveWeightedLaplacian_eq_divergence (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) (x : M) :
    positiveWeightedLaplacian g f u x = -Real.exp (f x) *
      divergenceG g (smoothSmul (fun y => Real.exp (-f y))
        (Real.contDiff_exp.contMDiff.comp f.contMDiff.neg) (gradG g u)) x := by
  rw [divergence_exp_neg_grad, ← mul_assoc, neg_mul_neg, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]

end RicciFlow.Geometry.Operator
