/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.RicciFormComplexTrace

/-! # The full complex trace of Kähler curvature -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Kahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
attribute [local instance] IsManifold.complexToReal

/-- Skewness for the Riemannian metric kills the real part of the complex curvature trace. -/
theorem complexCurvatureTrace_re_eq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hJ : IsComplexParallel g) (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    (LinearMap.trace ℂ E (complexCurvatureEndomorphism g hJ x X Y)).re = 0 := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (I := 𝓘(ℝ, E)) g x
  let R := (riemannOp (LeviCivita g) x X Y).toLinearMap
  have htr : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) R = 0 := by
    rw [trace_eq_ortho_sum g x R (fun i => b i) hb]
    apply Finset.sum_eq_zero
    intro i _
    have hs := riemannOp_metric_skew g x X Y (b i) (b i)
    rw [g.symm x (b i) (riemannOp (LeviCivita g) x X Y (b i))] at hs
    change g.inner x (riemannOp (LeviCivita g) x X Y (b i)) (b i) = 0
    linarith
  have hc := trace_restrictScalars (V := E) (complexCurvatureEndomorphism g hJ x X Y)
  change LinearMap.trace ℝ E
    ((complexCurvatureEndomorphism g hJ x X Y).restrictScalars ℝ) = 0 at htr
  linarith

/-- In the convention `ρ(X,Y) = Ric(JX,Y)`, the complex trace of the
Levi–Civita curvature is `-i ρ`. -/
theorem complexCurvatureTrace_eq_neg_I_mul_ricciForm
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hg : IsHermitian g) (hJ : IsComplexParallel g)
    (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    LinearMap.trace ℂ E (complexCurvatureEndomorphism g hJ x X Y) =
      -Complex.I * (ricciForm g x X Y : ℂ) := by
  apply Complex.ext
  · simpa using complexCurvatureTrace_re_eq_zero g hJ x X Y
  · simp
    linarith [ricciForm_eq_neg_im_complexCurvatureTrace hg hJ x X Y]

end RicciFlow.Geometry.Kahler
