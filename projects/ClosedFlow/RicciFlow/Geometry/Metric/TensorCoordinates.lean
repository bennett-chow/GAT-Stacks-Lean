/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
/-! # Orthonormal coordinates for metric and tensor norms

These identities use an actual metric-orthonormal basis. They retain empty
index sets and dimension zero and introduce no dimension-dependent loss.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [FiniteDimensional ℝ E] [Fintype Idx] in
/-- Orthonormal coordinates are metric inner products. -/
theorem basis_repr_eq_inner_of_orthonormal [Finite Idx] (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (v : TangentSpace I x) (i : Idx) :
    basis.repr v i = g.inner x v (basis i) := by
  let := Fintype.ofFinite Idx
  rw [basis_repr_eq_sum_inv_inner g x basis _
    (metricInverseInBasis_of_orthonormal g basis hON)]
  simp [identityInvMetric, diagonalInvMetric]

omit [FiniteDimensional ℝ E] in
/-- Parseval identity for an actual metric-orthonormal basis. -/
theorem inner_self_eq_sum_sq_of_orthonormal (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    g.inner x v v = ∑ i, (g.inner x v (basis i)) ^ 2 := by
  conv_lhs => arg 2; rw [← basis.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [basis_repr_eq_inner_of_orthonormal g basis hON]
  simp only [sq]

/-- The actual two-tensor squared norm is the sum of its squared orthonormal entries. -/
theorem normSq0S_two_eq_sum_sq_of_orthonormal (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (A : Tensor0SSpace 2 I x) :
    normSq0S g x 2 A = ∑ i, ∑ j, (A (fun k : Fin 2 => if k = 0 then basis i else basis j)) ^ 2 := by
  rw [normSq0S_identity_eq_sum_sq g x 2 basis
    (metricInverseInBasis_of_orthonormal g basis hON), sum_fin_two_fun]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [component0S_apply]
  congr 1
  ext k
  fin_cases k <;> simp
end DifferentialGeometry.Tensor0SBundle
