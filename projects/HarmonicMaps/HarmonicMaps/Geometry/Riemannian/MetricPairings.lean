/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram

/-!
# Metric pairings from the original covector components

The inverse metric recovers an arbitrary tangent pairing from its two
metric-dual covectors. The chart form uses the existing inverse Gram matrix.
Orthonormal contraction also recovers the metric stress against an arbitrary
endomorphism. No regularity of the tangent vectors or connection is imposed.
-/

section
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Recover a metric pairing by contracting the two metric-dual covectors. -/
theorem inner_eq_sum_inverseMetric_mul_inner
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (gInv : Idx → Idx → ℝ) (hinv : MetricInverseInBasis g x basis gInv)
    (V W : TangentSpace I x) :
    g.inner x V W = ∑ i, ∑ j, gInv i j * g.inner x V (basis j) *
      g.inner x W (basis i) := by
  classical
  calc
    g.inner x V W = g.inner x (∑ i, basis.coord i V • basis i) W := by
      rw [show (∑ i, basis.coord i V • basis i) = V from basis.sum_repr V]
    _ = ∑ i, basis.coord i V * g.inner x (basis i) W := by
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    _ = ∑ i, ∑ j, gInv i j * g.inner x V (basis j) * g.inner x W (basis i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [coord_eq_sum_inverseMetric_mul_inner g x basis gInv hinv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [g.symm x (basis j) V, g.symm x (basis i) W]

/-- Contract the metric-minus-gradient-square tensor in any orthonormal basis.
The scalar coefficient and tangent vectors are unrestricted. -/
theorem sum_orthonormal_stress_contraction
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis ι ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (G : κ → TangentSpace I x) (c : ℝ)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    (∑ i, ∑ j, (c * g.inner x (B i) (B j) -
        2 * ∑ a, g.inner x (G a) (B i) * g.inner x (G a) (B j)) *
      g.inner x (A (B i)) (B j)) =
      c * LinearMap.trace ℝ (TangentSpace I x) A -
        2 * ∑ a, g.inner x (A (G a)) (G a) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal g B hB
  have hcoord (V : TangentSpace I x) (i : ι) :
      B.repr V i = g.inner x V (B i) := by
    simpa [identityInvMetric, diagonalInvMetric] using
      basis_repr_eq_sum_inv_inner g x B _ hinv V i
  have hrec (V : TangentSpace I x) : (∑ i, g.inner x V (B i) • B i) = V := by
    simpa only [← hcoord V] using B.sum_repr V
  have hquad (V : TangentSpace I x) :
      (∑ i, ∑ j, g.inner x V (B i) * g.inner x V (B j) *
        g.inner x (A (B i)) (B j)) = g.inner x (A V) V := by
    conv_rhs => rw [← hrec V]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have htrace : (∑ i, ∑ j, g.inner x (B i) (B j) *
      g.inner x (A (B i)) (B j)) = LinearMap.trace ℝ (TangentSpace I x) A := by
    rw [linearMap_trace_eq_sum_inv_inner_apply g x B _ hinv A]
    simp only [hB, identityInvMetric, diagonalInvMetric]
  calc
    _ = c * (∑ i, ∑ j, g.inner x (B i) (B j) * g.inner x (A (B i)) (B j)) -
        2 * ∑ a, ∑ i, ∑ j, g.inner x (G a) (B i) * g.inner x (G a) (B j) *
          g.inner x (A (B i)) (B j) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by rw [htrace]; simp only [hquad]


end DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Tensor.Coordinates

open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The inverse chart metric contracts the actual covector components. -/
theorem inner_eq_sum_chartInvGram_mul_inner
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (V W : TangentSpace I x) :
    g.inner x V W = ∑ i, ∑ j, chartInvGramMatrix g α x i j *
      g.inner x V (chartBasisVecFiber (I := I) α j x) *
      g.inner x W (chartBasisVecFiber (I := I) α i x) := by
  simpa only [chartBasisFamily_apply] using
    Tensor0SBundle.inner_eq_sum_inverseMetric_mul_inner g x
      (chartBasisFamily (I := I) α hx) _ (Geometry.Connection.chartInvGram_inverse g α hx) V W

end DifferentialGeometry.Tensor.Coordinates
end
end
