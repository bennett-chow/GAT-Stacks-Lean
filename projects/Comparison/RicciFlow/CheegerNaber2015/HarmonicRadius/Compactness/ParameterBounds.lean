/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.ParameterFunctions

/-! # Component, ellipticity and divergence bounds on the common parameter ball -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} {r : ℝ}

/-- First derivative on the Euclidean domain is the true differential on the open subtype. -/
theorem partialDeriv_parameterScalar (z : coordinateBall n r) (k : ModelIndex n)
    {f : coordinateBall n r → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    partialDeriv k (parameterScalar f) (z : Coordinates n) =
      mfderiv (𝓡 n) 𝓘(ℝ) f z (modelBasis n k) := by
  have hh := mfderiv_chartBasisVecFiber_of_mdifferentiableAt z
    (hf.mdifferentiableAt (by simp)) (mem_chart_source _ _)
    (Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless z
      (mem_extChartAt_target z)) k
  rw [chartBasisVecFiber_coordinateBall] at hh
  exact ((partialDeriv_eqOn (scalarOnE_eq_parameterScalar z f) k) z.property).symm.trans hh.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}

theorem IsChart.partial_metricEntry_bound (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j k : ModelIndex n) :
    |partialDeriv k (parameterScalar (h.metricEntry i j)) (z : Coordinates n)| ≤
      coordinateJetBound n / r := by
  rw [← (partialDeriv_eqOn (scalarOnE_eq_parameterScalar z (h.metricEntry i j)) k) z.property,
    ← h.chartGramOnE_eq_scalarOnE_metricEntry]
  exact h.chartGram_derivative_bound z k i j

def inversePartialBound (n : ℕ) (m L r : ℝ) :=
  (coordinateInverseGradientBound n m / r) * (L * modelBasisBound n)

theorem IsChart.partial_inverseEntry_bound (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) (z : coordinateBall n r)
    (i j k : ModelIndex n) :
    |partialDeriv k (parameterScalar (h.inverseEntry i j)) (z : Coordinates n)| ≤
      inversePartialBound n m L r := by
  rw [partialDeriv_parameterScalar z k (h.contMDiff_inverseEntry i j),
    ← inner_gradFun h.coordinateMetric (h.inverseEntry i j) z (modelBasis n k)]
  apply (Riemannian.abs_inner_le_sqrt_mul_sqrt h.coordinateMetric z _ _).trans
  exact mul_le_mul (h.grad_inverseEntry_bound he z i j) (h.basis_length_le he z k)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (h.grad_inverseEntry_bound he z i j))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Uniform coercivity for the inverse metric on ordinary gradient components. -/
theorem IsChart.inverseEntry_coercive (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) (z : coordinateBall n r)
    (v : ModelIndex n → ℝ) :
    ∑ i, v i ^ 2 ≤ ((n : ℝ) * coordinateMetricBound n L) *
      (∑ i, ∑ j, h.inverseEntry i j z * v i * v j) := by
  let q := h.coordinateMetric
  let B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ := q.inner z
  let X (i : ModelIndex n) : Coordinates n := gradFun q (linearCoordinate i) z
  let w := ∑ i, v i • X i
  have hd (i j : ModelIndex n) : q.inner z (X i) (modelBasis n j) = if i = j then 1 else 0 := by
    rw [show q.inner z (X i) (modelBasis n j) =
      mfderiv (𝓡 n) 𝓘(ℝ) (linearCoordinate i) z (modelBasis n j) from inner_gradFun ..,
      ← partialDeriv_parameterScalar z j (contMDiff_linearCoordinate i),
      ← (partialDeriv_eqOn (scalarOnE_eq_parameterScalar z (linearCoordinate i)) j) z.property]
    exact partialDeriv_linearCoordinate z i j z.property
  have hwb (j : ModelIndex n) : q.inner z w (modelBasis n j) = v j := by
    dsimp only [w]
    change B (∑ i, v i • X i) (modelBasis n j) = _
    rw [map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (∑ i, v i * q.inner z (X i) (modelBasis n j)) = _
    simp only [hd, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hww : q.inner z w w = ∑ i, ∑ j, h.inverseEntry i j z * v i * v j := by
    dsimp only [w]
    change B (∑ i, v i • X i) (∑ i, v i • X i) = _
    simp only [map_sum, sum_apply, map_smul, smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change v i * (v j * q.inner z (X j) (X i)) = q.inner z (X i) (X j) * v i * v j
    rw [q.symm z (X j) (X i)]
    ring
  have hterm (j : ModelIndex n) : v j ^ 2 ≤ coordinateMetricBound n L * q.inner z w w := by
    have hv := Riemannian.abs_inner_le_sqrt_mul_sqrt q z w (modelBasis n j)
    rw [hwb] at hv
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hv.trans (mul_le_mul_of_nonneg_left
      (h.basis_length_le he z j) (Real.sqrt_nonneg _))) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (metric_inner_self_nonneg q z w), mul_comm] at hs
  rw [← hww]
  exact (Finset.sum_le_sum fun j _ => hterm j).trans_eq (by simp [ModelIndex, Coordinates]; ring)

end DifferentialGeometry.HarmonicRadius
