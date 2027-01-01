/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.HessianDivergence
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-! # Actual covector rough Laplacian of a scalar differential -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual covariant rough Laplacian of `du` is the differential of the
scalar Laplacian plus the Ricci action. No compactness or curvature bound enters. -/
theorem roughLap0SField_differential_apply
    (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) (v : TangentSpace I x) :
    roughLap0SField g (duSec u hu) x (fun _ : Fin 1 => v) =
      mvfderiv (I := I) (laplacian (metricCov g) g u) x v +
        metricRicciAt g x (vec2 v (gradientFun g u x)) := by
  have hh := hessian_divergence g ⟨u, hu⟩ x v
  change metricTraceFirstTwo0SAt g
      (metricNabla0S g (metricNabla0S g (duSec u hu)) x) (fun _ : Fin 1 => v) = _ at hh
  rw [roughLap0SField_apply, roughLap0STensor_apply, hh,
    differential1FormFun_apply_eq_mvfderiv]
  rfl

end RicciFlow.Geometry.Operator
