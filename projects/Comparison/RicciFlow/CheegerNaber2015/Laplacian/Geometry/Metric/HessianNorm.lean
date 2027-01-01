/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace

/-! The invariant metric Hessian norm in an arbitrary orthonormal basis. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The invariant Hessian norm is the actual Frobenius sum in any orthonormal basis. -/
theorem normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis
    (g : SmoothRiemannianMetric I M) (u : M → ℝ) (x : M) {n : ℕ}
    (B : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    normSq0S g x 2 (hessTensorAt g u x) =
      ∑ i, ∑ j, (hessFun g u x (B i) (B j)) ^ 2 := by
  classical
  let e := finTwoArrowEquiv (Fin n)
  rw [normSq0S_identity_eq_sum_sq g x 2 B
    (metricInverseInBasis_of_orthonormal g B hB)]
  have hs := Equiv.sum_comp e (fun p => (hessFun g u x (B p.1) (B p.2)) ^ 2)
  rw [Fintype.sum_prod_type] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro s _
  rfl

end DifferentialGeometry
