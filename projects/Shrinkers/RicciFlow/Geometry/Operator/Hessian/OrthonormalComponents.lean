/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.TensorCoordinates
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian

/-! # Orthonormal components of the intrinsic Hessian -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Fintype ι] [DecidableEq ι]

/-- The intrinsic Hessian square is the sum of its squared orthonormal components.
No differentiability is required for this algebraic identity for the canonical
(totalized) Hessian tensor. -/
theorem normSq_hessTensorAt_eq_sum_sq
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (B : Module.Basis ι ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) :
    normSq0S g x 2 (hessTensorAt g f x) = ∑ i, ∑ j, (hessFun g f x (B i) (B j)) ^ 2 := by
  rw [normSq0S_two_eq_sum_sq_of_orthonormal g B hB]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rfl

end DifferentialGeometry.Geometry.Operator
