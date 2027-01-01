/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.VectorField
import RicciFlow.Geometry.Metric.TensorCoordinates
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Gradient of a derivative along a parallel vector field -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [Fintype ι] [DecidableEq ι]

/-- At a point where the field is parallel, the derivative's gradient norm is
exactly the sum of the squared Hessian entries in that field direction. -/
theorem normGradSq_directionalDerivative_eq_sum_sq_of_parallel
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M)
    (hY : (LeviCivita g) Y x = 0)
    (B : Module.Basis ι ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) :
    normGradSqFun g (fun q => mvfderiv I f q (Y q)) x =
      ∑ i, (hessFun g f x (B i) (Y x)) ^ 2 := by
  rw [normGradSqFun_def, inner_self_eq_sum_sq_of_orthonormal g B hB]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradFun_metricDual_mvfderiv]
  have hh := hessFun_apply_field g hf Y x (B i)
  rw [hY, zero_apply, map_zero, sub_zero] at hh
  exact congrArg (fun a : ℝ => a ^ 2) hh.symm

end DifferentialGeometry.Geometry.Operator
