/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ProductSlices
import RicciFlow.Geometry.Metric.TensorCoordinates
import DifferentialGeometry.Geometry.Metric.Euclidean
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Horizontal components of a Euclidean product gradient -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {V F K N ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N] [Fintype ι]

/-- The full gradient square is the sum of squared horizontal directional
derivatives and the vertical slice gradient square. -/
theorem normGradSq_euclidean_product_eq_sum_add
    (h : SmoothRiemannianMetric J N) {u : V × N → ℝ}
    {x : V × N} (hu : MDifferentiableAt (𝓘(ℝ, V).prod J) 𝓘(ℝ) u x)
    (B : OrthonormalBasis ι ℝ V) :
    normGradSqFun ((euclideanMetric (E := V)).prod h) u x =
      (∑ i, (mvfderiv (𝓘(ℝ, V).prod J) u x (B i, 0)) ^ 2) +
        normGradSqFun h (fun y => u (x.1, y)) x.2 := by
  classical
  let e := euclideanMetric (E := V)
  rw [normGradSqFun_product_slices e h hu]
  congr 1
  let B₀ : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, V) x.1) := B.toBasis
  have hB : ∀ i j, e.inner x.1 (B₀ i) (B₀ j) = if i = j then 1 else 0 :=
    fun i j => B.inner_eq_ite i j
  rw [normGradSqFun_def, inner_self_eq_sum_sq_of_orthonormal e B₀ hB]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradFun_metricDual_mvfderiv]
  exact congrArg (fun a : ℝ => a ^ 2) (mvfderiv_prod_mk_left hu (B₀ i))

end DifferentialGeometry.Geometry.Operator
