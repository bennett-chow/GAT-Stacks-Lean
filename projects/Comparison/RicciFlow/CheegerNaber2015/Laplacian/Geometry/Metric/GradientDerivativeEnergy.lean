/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianNorm

/-! Original metric gradient-derivative energy equals the actual Hessian energy. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Connection Geometry.Operator Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The original covariant derivatives of the gradient have exactly the metric Hessian energy. -/
theorem sum_inner_cov_gradient_eq_normSq_hessian
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) {n : ℕ}
    (B : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    (∑ i, g.inner x ((LeviCivita g) (gradFun g u) x (B i))
      ((LeviCivita g) (gradFun g u) x (B i))) = normSq0S g x 2 (hessTensorAt g u x) := by
  rw [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis g u x B hB]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_self_eq_sum_sq_of_orthonormalBasis g x B hB]
  apply Finset.sum_congr rfl
  intro j _
  rw [hessFun_eq_cov_grad g hu]
end DifferentialGeometry
