/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Weighted finite sums in the canonical tensor metric

The metric-fibre norm triangle inequality and scalar finite Cauchy--Schwarz
control signed weighted sums of covariant tensors, at every rank. This is
the finite Hessian remainder bound used toward Bamler III,
arXiv:2009.03243v2, `Prop_construction_almost_radial`,
`eq_nab2_q_computation`. No geometric smallness estimate is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Finite scalar Cauchy--Schwarz for the actual metric norm of covariant tensors. -/
theorem normSq0S_sum_smul_le {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (a : ι → ℝ) (A : ι → Tensor0SSpace s I x) :
    normSq0S g x s (∑ i, a i • A i) ≤
      (∑ i, a i ^ 2) * ∑ i, normSq0S g x s (A i) := by
  classical
  let : InnerProductSpace.Core ℝ (Tensor0SSpace s I x) :=
    (tensor0SMetricData g x s).toCore
  let : NormedAddCommGroup (Tensor0SSpace s I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor0SSpace s I x) _ _ _
      (tensor0SMetricData g x s).toCore
  let : InnerProductSpace ℝ (Tensor0SSpace s I x) :=
    @InnerProductSpace.ofCore ℝ (Tensor0SSpace s I x) _ _ _
      (tensor0SMetricData g x s).toCore.toCore
  have hbridge (B : Tensor0SSpace s I x) : ‖B‖ ^ 2 = normSq0S g x s B :=
    tensor0S_norm_sq_eq_normSq0S g x B
  have hnorm := norm_sum_le Finset.univ (fun i => a i • A i)
  simp only [norm_smul, Real.norm_eq_abs] at hnorm
  calc
    _ = ‖∑ i, a i • A i‖ ^ 2 := (hbridge _).symm
    _ ≤ (∑ i, |a i| * ‖A i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ _ := by
      simpa only [sq_abs, hbridge] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖A i‖)

end DifferentialGeometry.Tensor0SBundle
