/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.Coefficients
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.ScalarFluxBounds

/-! # Local uniform convergence of the covariant and inverse chart entries -/

noncomputable section
open Matrix Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Tensor.Coordinates

/-- Two-sided ellipticity controls inversion in the entrywise norm. -/
theorem inverse_matrix_difference_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H A B : Matrix ι ι ℝ} {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hAG : A * G = 1) (hHB : H * B = 1)
    (hA : ∀ i j, |A i j| ≤ K) (hB : ∀ i j, |B i j| ≤ K)
    (hGH : ∀ i j, |G i j - H i j| ≤ ε) (i j : ι) :
    |A i j - B i j| ≤ (Fintype.card ι : ℝ) ^ 2 * K ^ 2 * ε := by
  have heq : A - B = A * (H - G) * B := by
    rw [mul_sub, sub_mul, mul_assoc, hHB, hAG, mul_one, one_mul]
  change |(A - B) i j| ≤ _
  rw [heq, Matrix.mul_apply]
  have hinner (t : ι) : |(A * (H - G)) i t| ≤ (Fintype.card ι : ℝ) * (K * ε) := by
    rw [Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, K * ε := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, Matrix.sub_apply, abs_sub_comm (H a t)]
        exact mul_le_mul (hA i a) (hGH a t) (abs_nonneg _) hK
      _ = _ := by simp
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : ι, (Fintype.card ι : ℝ) * (K * ε) * K := Finset.sum_le_sum fun t _ => by
      rw [abs_mul]
      exact mul_le_mul (hinner t) (hB t j) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

variable {n : ℕ} {r m L : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem IsChart.metricEntry_eq_evaluation (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j : ModelIndex n) :
    h.metricEntry i j z = pullbackMetricCoefficients g φ z (modelBasis n i) (modelBasis n j) :=
  h.coordinateMetric_inner ..

theorem abs_metricCoefficients_sub_apply_le {G H : MetricCoefficients n} (i j : ModelIndex n) :
    |G (modelBasis n i) (modelBasis n j) - H (modelBasis n i) (modelBasis n j)| ≤
      ‖G - H‖ * modelBasisBound n ^ 2 := by
  let v := modelBasis n i
  let w := modelBasis n j
  change ‖((G - H) v) w‖ ≤ _
  calc
    _ ≤ ‖(G - H) v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖G - H‖ * ‖v‖) * ‖w‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖G - H‖ * modelBasisBound n) * modelBasisBound n :=
      mul_le_mul (mul_le_mul_of_nonneg_left (modelBasis_norm_bounds i).1 (norm_nonneg _))
        (modelBasis_norm_bounds j).1 (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (modelBasisBound_pos n).le)
    _ = _ := by ring

/-- Every compact parameter subset has uniform simultaneous Cauchy control for
all covariant and contravariant entries along the coefficient subsequence. -/
theorem chartEntries_uniformCauchyOn {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {σ : ℕ → ℕ} {G : C(coordinateBall n r, MetricCoefficients n)}
    (hc : ∀ K : Set (coordinateBall n r), IsCompact K → TendstoUniformlyOn
      (fun i (z : coordinateBall n r) =>
        pullbackMetricCoefficients (g (σ i)) (φ (σ i)) (z : Coordinates n)) G atTop K)
    {K : Set (Coordinates n)} (hK : IsCompact K) (hKU : K ⊆ ball 0 r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ K, ∀ l t,
      |parameterScalar ((h (σ i)).chart.metricEntry l t) x -
        parameterScalar ((h (σ j)).chart.metricEntry l t) x| ≤ ε ∧
      |parameterScalar ((h (σ i)).chart.inverseEntry l t) x -
        parameterScalar ((h (σ j)).chart.inverseEntry l t) x| ≤ ε := by
  let b := modelBasisBound n
  let a := coordinateInverseBound n m
  let d := (1 + (n : ℝ) ^ 2 * a ^ 2) * (1 + b ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  let η := ε / d
  have hη : 0 < η := div_pos hε hd
  let K' := ((↑) : coordinateBall n r → Coordinates n) ⁻¹' K
  have hk' : IsCompact K' := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp (hc K' hk') (η / 2) (half_pos hη))
  refine ⟨N, fun i hi j hj x hx l t => ?_⟩
  let z : coordinateBall n r := ⟨x, hKU hx⟩
  let F (s) := pullbackMetricCoefficients (g (σ s)) (φ (σ s)) (z : Coordinates n)
  have hdij : ‖F i - F j‖ ≤ η := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right (F i) (F j) (G z)).trans (by
      have h1 := hN i hi z hx
      have h2 := hN j hj z hx
      change dist (G z) (F i) < η / 2 at h1
      change dist (G z) (F j) < η / 2 at h2
      linarith [dist_comm (F i) (G z), dist_comm (F j) (G z)])
  let Q (s : ℕ) : Matrix (ModelIndex n) (ModelIndex n) ℝ := fun u v =>
    (h (σ s)).chart.metricEntry u v z
  let A (s : ℕ) : Matrix (ModelIndex n) (ModelIndex n) ℝ := fun u v =>
    (h (σ s)).chart.inverseEntry u v z
  have hq (u v) : |Q i u v - Q j u v| ≤ η * b ^ 2 := by
    simpa only [Q, IsChart.metricEntry_eq_evaluation] using
      (abs_metricCoefficients_sub_apply_le (G := F i) (H := F j) u v).trans
        (mul_le_mul_of_nonneg_right hdij (sq_nonneg _))
  have ha (s u v) : |A s u v| ≤ a := by
    dsimp only [A, IsChart.inverseEntry]
    rw [(h (σ s)).chart.inner_grad_linearCoordinate]
    exact (h (σ s)).chart.chartInvGram_bound (h (σ s)).ellipticity z u v
  have hinv := inverse_matrix_difference_le (coordinateInverseBound_nonneg n m)
    (mul_nonneg hη.le (sq_nonneg b)) ((h (σ i)).chart.entries_inverse z).2
    ((h (σ j)).chart.entries_inverse z).1 (ha i) (ha j) hq l t
  have hde : η * d = ε := div_mul_cancel₀ _ hd.ne'
  change |parameterScalar _ (z : Coordinates n) - parameterScalar _ (z : Coordinates n)| ≤ _ ∧
    |parameterScalar _ (z : Coordinates n) - parameterScalar _ (z : Coordinates n)| ≤ _
  simp only [parameterScalar_apply]
  constructor
  · apply (hq l t).trans
    rw [← hde]
    apply mul_le_mul_of_nonneg_left _ hη.le
    dsimp [d]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg a))
      (by positivity : 0 ≤ 1 + b ^ 2)]
  · apply hinv.trans
    change (Fintype.card (ModelIndex n) : ℝ) ^ 2 * a ^ 2 * (η * b ^ 2) ≤ ε
    rw [← hde]
    have hn : Fintype.card (ModelIndex n) = n := by simp [ModelIndex, Coordinates]
    rw [hn]
    dsimp only [d]
    nlinarith [mul_nonneg hη.le (sq_nonneg b), mul_nonneg hη.le
      (mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg a))]

end DifferentialGeometry.HarmonicRadius
