/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.TensorCoordinates
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Tensor.RSTensor.Algebra.Product
/-! # Basis-independent covariant tensor squares

The two first slots are contracted by the actual metric. The construction is a
Gram square for any two-tensor and the usual square for a symmetric tensor.
No ambient tangent-space norm replaces the chosen metric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Metric
/-- The square of a covariant two-tensor, formed by intrinsic metric contraction
of the first slot in each factor. It agrees with the symmetric endomorphism
square when the input tensor is symmetric. -/
def tensorSquare (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor0SSpace 2 I x) : Tensor0SSpace 2 I x :=
  metricTraceFirstTwo0STensor g
    (Tensor0SSpace.domDomCongr (Tensor0SSpace.product A A)
      (Equiv.swap (1 : Fin 4) 2))

omit [T2Space M] in
/-- Evaluation of the intrinsic square in any metric-orthonormal basis. -/
theorem tensorSquare_apply {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (B : Module.Basis Idx ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (A : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    tensorSquare g A (vec2 v w) = ∑ i, A (vec2 (B i) v) * A (vec2 (B i) w) := by
  classical
  rw [tensorSquare, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g B _
      (metricInverseInBasis_of_orthonormal g B hB)]
  unfold metricTrace0S2InBasis
  simp only [identityInvMetric, DifferentialGeometry.Tensor0SBundle.diagonalInvMetric,
    ite_mul, one_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply]
  congr 1
  · congr 1
    ext k
    fin_cases k <;> rfl
  · congr 1
    ext k
    fin_cases k <;> rfl
end RicciFlow.Geometry.Metric
namespace RicciFlow.Geometry.Metric
omit [T2Space M] in
/-- An intrinsic contracted square is symmetric, even for a nonsymmetric input tensor. -/
theorem tensorSquare_symm (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor0SSpace 2 I x) (v w : TangentSpace I x) :
    tensorSquare g A (vec2 v w) = tensorSquare g A (vec2 w v) := by
  obtain ⟨B,hB⟩ := exists_orthonormal_basis g x
  rw [tensorSquare_apply g B hB, tensorSquare_apply g B hB]
  simp only [mul_comm]

omit [T2Space M] in
/-- Every intrinsic contracted square is positive semidefinite. -/
theorem tensorSquare_nonneg (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor0SSpace 2 I x) (v : TangentSpace I x) :
    0 ≤ tensorSquare g A (vec2 v v) := by
  obtain ⟨B,hB⟩ := exists_orthonormal_basis g x
  rw [tensorSquare_apply g B hB]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

omit [T2Space M] in
/-- Squaring a scalar multiple has the exact quadratic homogeneity. -/
theorem tensorSquare_smul (g : SmoothRiemannianMetric I M) {x : M}
    (c : ℝ) (A : Tensor0SSpace 2 I x) :
    tensorSquare g (c • A) = c^2 • tensorSquare g A := by
  obtain ⟨B,hB⟩ := exists_orthonormal_basis g x
  apply tensor0SSpace_ext 2 x
  intro slots
  have he : vec2 (slots 0) (slots 1) = slots := by ext i; fin_cases i <;> simp [vec2]
  rw [← he, Tensor0SSpace.smul_apply, tensorSquare_apply g B hB,
    tensorSquare_apply g B hB]
  simp only [Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [T2Space M] in
/-- The zero tensor has zero square, including in dimension zero. -/
theorem tensorSquare_zero (g : SmoothRiemannianMetric I M) (x : M) :
    tensorSquare g (0 : Tensor0SSpace 2 I x) = 0 := by
  simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0)] using
    tensorSquare_smul g 0 (0 : Tensor0SSpace 2 I x)
end RicciFlow.Geometry.Metric
