/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.Naturality
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.FirstJet
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli

/-! # Uniform convergence of the metric in centered elliptic harmonic charts -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry

abbrev MetricCoefficients (n : ℕ) := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ

def coefficientLipschitzConstant (n : ℕ) (r : ℝ) : ℝ≥0 :=
  Real.toNNReal ((n : ℝ) ^ 3 * ((1 / 1000 : ℝ) / r))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}

theorem IsChart.lipschitz_pullbackMetricCoefficients (h : IsChart g o r φ) :
    LipschitzWith (coefficientLipschitzConstant n r)
      (fun z : coordinateBall n r => pullbackMetricCoefficients g φ (z : Coordinates n)) := by
  have hs := contDiffOn_pullback_metric_coefficients g isOpen_ball h.smooth
  have hl := (convex_ball (0 : Coordinates n) r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => (hs.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    (C := coefficientLipschitzConstant n r) (fun x hx => by
      change ‖fderiv ℝ (pullbackMetricCoefficients g φ) x‖ ≤
        ((coefficientLipschitzConstant n r : ℝ≥0) : ℝ)
      rw [coefficientLipschitzConstant, Real.coe_toNNReal _ (by have := h.radius_pos; positivity)]
      exact h.fderiv_pullbackMetricCoefficients_norm_le hx)
  exact fun x y => hl x.property y.property

theorem IsEllipticChart.norm_metricCoefficients_le (h : IsEllipticChart g m L o r φ)
    (z : coordinateBall n r) : ‖pullbackMetricCoefficients g φ z‖ ≤ L ^ 2 := by
  let A := pullbackMetricCoefficients g φ (z : Coordinates n)
  have hu (v : Coordinates n) : Real.sqrt (A v v) ≤ L * ‖v‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg h.ellipticity.upper_nonneg (norm_nonneg _), ?_⟩
    rw [mul_pow]
    exact h.ellipticity.upper _ z.property v
  apply A.opNorm_le_bound (sq_nonneg _)
  intro v
  apply (A v).opNorm_le_bound (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  intro w
  have hh := Riemannian.abs_inner_le_sqrt_mul_sqrt g (φ z)
    (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) v)
    (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) w)
  exact hh.trans ((mul_le_mul (hu v) (hu w) (Real.sqrt_nonneg _)
    (mul_nonneg h.ellipticity.upper_nonneg (norm_nonneg _))).trans_eq (by ring))

def IsChart.metricCoefficientMap (h : IsChart g o r φ) :
    C(coordinateBall n r, MetricCoefficients n) :=
  ⟨_, h.lipschitz_pullbackMetricCoefficients.continuous⟩

/-- A subsequence converges uniformly on every compact subset of the entire
common parameter ball in operator norm. The limit metric is Lipschitz,
symmetric, and retains the original quadratic ellipticity constants. -/
theorem exists_chartMetric_limit {n : ℕ} {r m L : ℝ} (M : ℕ → Type*)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (o : ∀ i, M i) (φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i))
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)), StrictMono σ ∧
      (∀ K : Set (coordinateBall n r), IsCompact K → TendstoUniformlyOn
        (fun i (z : coordinateBall n r) =>
          pullbackMetricCoefficients (g (σ i)) (φ (σ i)) (z : Coordinates n)) G atTop K) ∧
      LipschitzWith (coefficientLipschitzConstant n r) G ∧
      (∀ z v w, G z v w = G z w v) ∧
      (∀ z v, m ^ 2 * ‖v‖ ^ 2 ≤ G z v v ∧ G z v v ≤ L ^ 2 * ‖v‖ ^ 2) := by
  let F (i : ℕ) := (h i).chart.metricCoefficientMap
  let D := coefficientLipschitzConstant n r
  have hLip (i) : LipschitzWith D (F i) := (h i).chart.lipschitz_pullbackMetricCoefficients
  have hEq : Equicontinuous (fun i => (F i : coordinateBall n r → MetricCoefficients n)) := by
    intro z
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε / ((D : ℝ) + 1), div_pos hε (by positivity), ?_⟩
    intro w hw i
    apply ((hLip i).dist_le_mul ..).trans_lt
    have hh := (lt_div_iff₀ (by positivity : 0 < (D : ℝ) + 1)).mp hw
    nlinarith [show 0 ≤ dist w z from dist_nonneg, dist_comm w z]
  let : LocallyCompactSpace (coordinateBall n r) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  obtain ⟨σ, G, hσ, hconv⟩ := Analysis.arzela_ascoli_subseq_tendsto_of_pointwise_compact F hEq
    (fun z => ⟨closedBall 0 (L ^ 2), isCompact_closedBall _ _, Filter.Eventually.of_forall fun i =>
      mem_closedBall_zero_iff.mpr ((h i).norm_metricCoefficients_le z)⟩)
  have hpt (z : coordinateBall n r) : Tendsto (fun i => F (σ i) z) atTop (𝓝 (G z)) :=
    (continuous_eval_const z).continuousAt.tendsto.comp hconv
  have hbil (z : coordinateBall n r) (v w : Coordinates n) :
      Tendsto (fun i => F (σ i) z v w) atTop (𝓝 (G z v w)) :=
    ((continuous_id (X := MetricCoefficients n)).clm_apply (continuous_const (y := v))
      |>.clm_apply (continuous_const (y := w))).continuousAt.tendsto.comp (hpt z)
  refine ⟨σ, G, hσ, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv,
    ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    exact le_of_tendsto ((hpt z).dist (hpt w)) (Filter.Eventually.of_forall fun i =>
      (hLip (σ i)).dist_le_mul z w)
  · intro z v w
    apply tendsto_nhds_unique (hbil z v w)
    apply (hbil z w v).congr'
    exact Filter.Eventually.of_forall fun i => (g (σ i)).symm _ _ _
  · intro z v
    exact ⟨ge_of_tendsto (hbil z v v) (Filter.Eventually.of_forall fun i =>
      (h (σ i)).ellipticity.lower _ z.property v),
      le_of_tendsto (hbil z v v) (Filter.Eventually.of_forall fun i =>
        (h (σ i)).ellipticity.upper _ z.property v)⟩

end DifferentialGeometry.HarmonicRadius
