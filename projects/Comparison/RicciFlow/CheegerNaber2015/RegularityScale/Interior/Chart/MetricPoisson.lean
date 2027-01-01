/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.InverseEntries
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.InverseLaplacian

/-! # Bounded right-hand side for the harmonic-coordinate metric system in (7.13) -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
  Geometry.Curvature Tensor.Coordinates Tensor0SBundle

def coordinateGradientBound (n : ℕ) (m : ℝ) :=
  (n : ℝ) * Real.sqrt (coordinateInverseBound n m) * coordinateJetBound n

theorem coordinateGradientBound_nonneg (n : ℕ) (m : ℝ) : 0 ≤ coordinateGradientBound n m :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (coordinateJetBound_nonneg n)

def coordinatePoissonBound (n : ℕ) (m L N : ℝ) :=
  (n : ℝ) ^ 2 * (coordinateMetricBound n L * coordinateInverseLaplacianBound n m N +
    2 * coordinateGradientBound n m * coordinateInverseGradientBound n m) *
    coordinateMetricBound n L

theorem coordinatePoissonBound_nonneg (n : ℕ) (m L : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ coordinatePoissonBound n m L N := by
  have := coordinateHessianBound_nonneg n m
  have := coordinateInverseBound_nonneg n m
  have := coordinateGradientBound_nonneg n m
  unfold coordinatePoissonBound coordinateMetricBound coordinateInverseLaplacianBound
    coordinateInverseGradientBound
  positivity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}

theorem IsChart.grad_metricEntry_bound (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L) (z : coordinateBall n r)
    (i j : ModelIndex n) :
    Real.sqrt (normGradSqFun h.coordinateMetric (h.metricEntry i j) z) ≤
      coordinateGradientBound n m / r := by
  let q := h.coordinateMetric
  let J := coordinateJetBound n / r
  let K := coordinateInverseBound n m
  have hK : 0 ≤ K := coordinateInverseBound_nonneg n m
  have hJ : 0 ≤ J := div_nonneg (coordinateJetBound_nonneg n) h.radius_pos.le
  have hinv (a b : ModelIndex n) : |chartInvGramMatrix q z z a b| ≤ K := by
    have hh := h.chartInvGram_bound he z a b
    rw [chartInvGramOnE_def] at hh
    change |chartInvGramMatrix q z ((extChartAt (𝓡 n) z).symm (extChartAt (𝓡 n) z z)) a b| ≤ K
      at hh
    rwa [(extChartAt (𝓡 n) z).left_inv (mem_extChartAt_source z)] at hh
  let d (a : ModelIndex n) := partialDeriv a (scalarOnE (I := 𝓡 n) z (h.metricEntry i j))
    (extChartAt (𝓡 n) z z)
  have hd (a) : |d a| ≤ J := by
    dsimp only [d]
    rw [← h.chartGramOnE_eq_scalarOnE_metricEntry z i j]
    exact h.chartGram_derivative_bound z a i j
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg (coordinateGradientBound_nonneg _ _) h.radius_pos.le, ?_⟩
  rw [normGradSqFun_eq_chartInvGram_sum q z (FiberBundle.mem_baseSet_trivializationAt' z)
    (Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless z
      (mem_extChartAt_target z))]
  change (∑ a, ∑ b, chartInvGramMatrix q z z a b * d b * d a) ≤ _
  calc
    _ ≤ ∑ _a : ModelIndex n, ∑ _b : ModelIndex n, K * J * J := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hinv a b) (hd b) (abs_nonneg _) hK) (hd a)
        (abs_nonneg _) (mul_nonneg hK hJ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
        nsmul_eq_mul]
      change (n : ℝ) * (n * (K * J * J)) = (n * Real.sqrt K * coordinateJetBound n / r) ^ 2
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hK]
      dsimp only [J]
      ring

/-- The scalar Poisson right-hand side for each covariant metric entry is
bounded only in terms of the dimension, ellipticity and the Ricci norm.
This derives the harmonic-coordinate cancellation via the dual coordinates. -/
theorem IsChart.laplacian_metricEntry_bound [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ (Coordinates n))] (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (Metric.ball 0 r) m L) (hr : r ≤ 1)
    (z : coordinateBall n r) {N : ℝ}
    (hRic : Real.sqrt (normSq0S g (φ z) 2 (metricRicciAt g (φ z))) ≤ N) (i j : ModelIndex n) :
    |laplacian (LeviCivita h.coordinateMetric) h.coordinateMetric (h.metricEntry i j) z| ≤
      coordinatePoissonBound n m L N / r ^ 2 := by
  let q := h.coordinateMetric
  let G := h.metricEntry
  let A := h.inverseEntry
  let C := coordinateMetricBound n L
  let D := coordinateGradientBound n m
  let E := coordinateInverseGradientBound n m
  let P := coordinateInverseLaplacianBound n m N
  have hC : 0 ≤ C := sq_nonneg _
  have hD : 0 ≤ D / r := div_nonneg (coordinateGradientBound_nonneg n m) h.radius_pos.le
  have hE : 0 ≤ E / r := by
    have := coordinateHessianBound_nonneg n m
    unfold E coordinateInverseGradientBound
    exact div_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) h.radius_pos.le
  have hP : 0 ≤ P / r ^ 2 := (abs_nonneg _).trans (h.laplacian_inverseEntry_bound he hr z hRic i j)
  have hG (a b : ModelIndex n) : |G a b z| ≤ C := by
    have hh := h.chartGram_bound he z a b
    simpa only [G, IsChart.metricEntry, chartGramMatrix_apply, chartBasisVecFiber_coordinateBall]
      using hh
  let F (a b : ModelIndex n) := G i a z * laplacian (LeviCivita q) q (A a b) z +
    2 * q.inner z (gradFun q (G i a) z) (gradFun q (A a b) z)
  let T := C * (P / r ^ 2) + 2 * ((D / r) * (E / r))
  have hT : 0 ≤ T := add_nonneg (mul_nonneg hC hP) (mul_nonneg (by norm_num) (mul_nonneg hD hE))
  have hf (a b : ModelIndex n) : |F a b| ≤ T := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add (mul_le_mul (hG i a) (h.laplacian_inverseEntry_bound he hr z hRic a b)
      (abs_nonneg _) hC) (mul_le_mul_of_nonneg_left
        ((Riemannian.abs_inner_le_sqrt_mul_sqrt q z _ _).trans (mul_le_mul
          (h.grad_metricEntry_bound he z i a) (h.grad_inverseEntry_bound he z a b)
          (Real.sqrt_nonneg _) hD)) (by norm_num))
  rw [laplacian_inverse_entries q G A h.contMDiff_metricEntry h.contMDiff_inverseEntry
    h.entries_inverse z i j, abs_neg]
  change |∑ b, (∑ a, F a b) * G b j z| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b : ModelIndex n, (((n : ℝ) * T) * C) := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul]
      refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (hG b j) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hT)
      exact (Finset.sum_le_sum fun a _ => hf a b).trans_eq (by simp [ModelIndex, Coordinates])
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
        nsmul_eq_mul]
      dsimp only [coordinatePoissonBound, C, D, E, P, T]
      ring

end DifferentialGeometry.HarmonicRadius
