/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Geometry.Metric.TensorFiniteSum
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Hessian norm from the splitting defect and diagonal Gram errors

This pointwise tensor estimate is the Hessian reduction in Bamler III,
arXiv:2009.03243v2, `Prop_extending_splitting_maps_almost_radial`, preceding
`eq_nabq_4a_abs_value`. It applies to arbitrary functions and real coefficients,
including dimension zero and an empty coordinate family. No flow or integral
estimate is needed. The splitting-extension application takes `c = 2`.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Hessian is bounded by its splitting defect and the diagonal
Gram errors, with no differentiability or nondegeneracy hypotheses. -/
theorem hessian_normSq_le_splitting_defect_and_diagonal_gram
    (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    {k : ℕ} (y : Fin k → M → ℝ) (c : ℝ) (x : M) :
    normSq0S g x 2 (hessTensorAt g u x) ≤
      2 * normSq0S g x 2
        (hessTensorAt g u x - c • (metricTensor0S g x - ∑ j : Fin k,
          (differential1FormFun (I := I) (y j) x).product
            (differential1FormFun (I := I) (y j) x))) +
        8 * c ^ 2 * (k : ℝ) * (∑ j : Fin k, (normGradSqFun g (y j) x - 1) ^ 2) +
        4 * c ^ 2 * (Module.finrank ℝ E : ℝ) + 8 * c ^ 2 * (k : ℝ) ^ 2 := by
  classical
  let A (j : Fin k) := (differential1FormFun (I := I) (y j) x).product
    (differential1FormFun (I := I) (y j) x)
  let Q (j : Fin k) := normGradSqFun g (y j) x
  let G := metricTensor0S g x - ∑ j : Fin k, A j
  have hmetric : normSq0S g x 2 (metricTensor0S g x) =
      (Module.finrank ℝ E : ℝ) := by
    simpa only [normSq0S_eq_inner, metricTracePair0SAt] using
      metricTracePair0SAt_metric g x
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have hprod (j : Fin k) : normSq0S g x 2 (A j) = Q j ^ 2 := by
    rw [show A j = (differential1FormFun (I := I) (y j) x).product
      (differential1FormFun (I := I) (y j) x) from rfl,
      normSq0S_prod g x (s := 1) (q := 1) B
        (metricInverseInBasis_identity_of_orthonormal g B hB)
        (differential1FormFun (I := I) (y j) x) (differential1FormFun (I := I) (y j) x),
      normSq0S_eq_inner,
      DifferentialGeometry.Geometry.Curvature.inner0S_differential1FormFun_pair_eq_grad_inner]
    exact (pow_two (Q j)).symm
  have hsum : normSq0S g x 2 (∑ j : Fin k, A j) ≤
      (k : ℝ) * ∑ j : Fin k, Q j ^ 2 := by
    simpa only [one_pow, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hprod] using
      normSq0S_sum_smul_le g x 2 (fun _ : Fin k => (1 : ℝ)) A
  have hdiag : (∑ j : Fin k, Q j ^ 2) ≤
      2 * (∑ j : Fin k, (Q j - 1) ^ 2) + 2 * (k : ℝ) := by
    calc
      _ ≤ ∑ j : Fin k, (2 * (Q j - 1) ^ 2 + 2) := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith only [sq_nonneg (Q j - 2)]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
  have hG : normSq0S g x 2 G ≤
      2 * (Module.finrank ℝ E : ℝ) +
        4 * (k : ℝ) * (∑ j : Fin k, (Q j - 1) ^ 2) + 4 * (k : ℝ) ^ 2 := by
    have hsub := normSq0S_sub_le g x 2 (metricTensor0S g x) (∑ j : Fin k, A j)
    rw [hmetric] at hsub
    have hscale := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg (α := ℝ) k)
    change normSq0S g x 2 G ≤ _ at hsub
    nlinarith only [hsub, hsum, hscale]
  have hsplit := normSq0S_add_le g x 2 (hessTensorAt g u x - c • G) (c • G)
  rw [sub_add_cancel, normSq0S_smul] at hsplit
  have hscale := mul_le_mul_of_nonneg_left hG (sq_nonneg c)
  change normSq0S g x 2 (hessTensorAt g u x) ≤
    2 * normSq0S g x 2 (hessTensorAt g u x - c • G) +
      8 * c ^ 2 * (k : ℝ) * (∑ j : Fin k, (Q j - 1) ^ 2) +
      4 * c ^ 2 * (Module.finrank ℝ E : ℝ) + 8 * c ^ 2 * (k : ℝ) ^ 2
  nlinarith only [hsplit, hscale]

end DifferentialGeometry.Geometry.Operator
