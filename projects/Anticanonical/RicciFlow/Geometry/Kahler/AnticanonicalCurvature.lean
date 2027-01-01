/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalBundle
import RicciFlow.Geometry.Kahler.CurvatureTrace
import RicciFlow.LinearAlgebra.TopAlternatingTrace

/-! # The determinant representation applied to Kähler curvature

These are fiber identities. The action is defined by insertion of the actual
tangent curvature in the argument slots of a top form and transposition onto
its dual. Its scalar is computed only after the action has been constructed.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
attribute [local instance] IsManifold.complexToReal

/-- Infinitesimal determinant action of the tangent curvature on the actual anticanonical fiber. -/
def anticanonicalCurvatureAction {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hJ : IsComplexParallel g) (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    AnticanonicalBundle E M x →L[ℂ] AnticanonicalBundle E M x :=
  ContinuousAlternatingMap.dualSlotActionCLM
    (complexCurvatureEndomorphism g hJ x X Y).toContinuousLinearMap (Module.finBasis ℂ E)

theorem anticanonicalCurvatureAction_eq_trace {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hJ : IsComplexParallel g) (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    anticanonicalCurvatureAction hJ x X Y =
      LinearMap.trace ℂ E (complexCurvatureEndomorphism g hJ x X Y) •
        ContinuousLinearMap.id ℂ (AnticanonicalBundle E M x) :=
  ContinuousAlternatingMap.dualSlotActionCLM_eq_trace_smul _ _

theorem anticanonicalCurvatureAction_eq_neg_I_mul_ricciForm
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hg : IsHermitian g) (hJ : IsComplexParallel g)
    (x : M) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    anticanonicalCurvatureAction hJ x X Y =
      (-Complex.I * (ricciForm g x X Y : ℂ)) • ContinuousLinearMap.id ℂ _ := by
  rw [anticanonicalCurvatureAction_eq_trace, complexCurvatureTrace_eq_neg_I_mul_ricciForm hg]

end RicciFlow.Geometry.Kahler
