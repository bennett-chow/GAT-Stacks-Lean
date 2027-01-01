/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.MetricHessian
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.CurvatureFromHessians

/-! # An intrinsic curvature bound at the center of any Einstein harmonic chart -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n

theorem IsEllipticChart.curvature_le_of_covariantHessian {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M}
    {r m L : ℝ} (h : IsEllipticChart g m L o r φ) (z : coordinateBall n r) {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ i j, ‖fderiv ℝ (fderiv ℝ (h.chart.covariant i j)) (z : E)‖ ≤ K) :
    let d : ℝ := n
    let A := coordinateInverseBound n m
    riemannCurvatureNorm g (φ z) ≤ d ^ 5 * A ^ 2 * coordinateMetricBound n L *
      (24 * d ^ 3 * A ^ 2 * (coordinateJetBound n / r) ^ 2 +
        6 * d * A * (K * modelBasisBound n ^ 2)) := by
  have h2 i j (a b : Idx) : |partialDeriv a (partialDeriv b
      (chartGramOnE h.chart.coordinateMetric z i j)) (z : E)| ≤ K * modelBasisBound n ^ 2 := by
    let Q := h.chart.covariant i j
    have he := scalarOnE_eq_parameterScalar z (h.chart.metricEntry i j)
    rw [h.chart.chartGramOnE_eq_scalarOnE_metricEntry, partialDeriv_eqOn (partialDeriv_eqOn he b) a
      z.property]
    change |jetDir (modelBasis n a) (jetDir (modelBasis n b) Q) (z : E)| ≤ _
    have hQ : ContDiffAt ℝ 2 Q (z : E) :=
      ((contDiffOn_parameterScalar (h.chart.contMDiff_metricEntry i j)).contDiffAt
        (isOpen_ball.mem_nhds z.property)).of_le (by simp)
    rw [jetDir_jetDir_eq_hessian hQ]
    let H := fderiv ℝ (fderiv ℝ Q) (z : E)
    have hD : ‖H (modelBasis n a)‖ ≤ K * modelBasisBound n :=
      (H.le_opNorm _).trans (mul_le_mul (hH i j) (modelBasis_norm_bounds a).1 (norm_nonneg _) hK)
    exact ((H (modelBasis n a)).le_opNorm _).trans ((mul_le_mul hD (modelBasis_norm_bounds b).1
      (norm_nonneg _) (mul_nonneg hK (modelBasisBound_pos n).le)).trans_eq (by ring))
  have hcurv := riemannCurvatureNorm_le_of_chart_jet_bounds h.chart.coordinateMetric z
    (sq_nonneg _) (div_nonneg (coordinateJetBound_nonneg n) h.chart.radius_pos.le)
    (mul_nonneg hK (sq_nonneg (modelBasisBound n))) (coordinateInverseBound_nonneg n m)
    (h.chart.chartGram_bound h.ellipticity z) (h.chart.chartGram_derivative_bound z)
    (fun a b i j => h2 i j a b) (h.chart.chartInvGram_bound h.ellipticity z)
  rw [← h.chart.coordinateMetric_curvature z]
  simpa only [Coordinates, finrank_euclideanSpace_fin, coordinateMetricBound] using hcurv

universe u
private structure EinsteinChart (n : ℕ) (m L N : ℝ) where
  M : Type u
  [top : TopologicalSpace M]
  [atlas : ChartedSpace (Coordinates n) M]
  [manifold : IsManifold (𝓡 n) ∞ M]
  [separated : T2Space M]
  [sigmaCompact : SigmaCompactSpace M]
  g : SmoothRiemannianMetric (𝓡 n) M
  p : M
  φ : OpenPartialHomeomorph (Coordinates n) M
  chart : IsEllipticChart g m L p 1 φ
  c : ℝ
  einstein : HasEinsteinConstantOn g (φ '' ball 0 1) c
  bound : |c| ≤ N

attribute [local instance] EinsteinChart.top EinsteinChart.atlas EinsteinChart.manifold
  EinsteinChart.separated EinsteinChart.sigmaCompact

private theorem exists_uniform_einstein_chart_curvature [NeZero (Module.finrank ℝ (Coordinates n))]
    (m L N : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ H : EinsteinChart.{u} n m L N,
      riemannCurvatureNorm H.g H.p ≤ C := by
  classical
  by_contra! hfail
  choose S hS using fun j : ℕ => hfail (j+1) (by positivity)
  have hcomp (i j : Idx) : ∃ D : ℝ≥0, ∀ s,
      ‖fderiv ℝ (fderiv ℝ ((S s).chart.chart.covariant i j)) (0 : E)‖ ≤ D := by
    obtain ⟨t, ht, _, D, hD⟩ := exists_einstein_covariant_hessian_bounds (by norm_num)
      (fun s => (S s).chart) (fun s => (S s).einstein) (fun s => (S s).bound)
      (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) i j
    exact ⟨D, fun s => (hD s).1 0 (mem_closedBall_self ht.le)⟩
  choose D hD using hcomp
  let K := ∑ i, ∑ j, D i j
  have hK (i j : Idx) : D i j ≤ K :=
    (Finset.single_le_sum (f := D i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, D l k) (fun _ _ => zero_le) (Finset.mem_univ i))
  let A := coordinateInverseBound n m
  let C := (n : ℝ) ^ 5 * A ^ 2 * coordinateMetricBound n L *
    (24 * n ^ 3 * A ^ 2 * (coordinateJetBound n / 1) ^ 2 +
      6 * n * A * ((K : ℝ) * modelBasisBound n ^ 2))
  obtain ⟨s, hs⟩ := exists_nat_gt C
  let z : coordinateBall n 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hcurv : riemannCurvatureNorm (S s).g ((S s).φ z) ≤ C :=
    IsEllipticChart.curvature_le_of_covariantHessian (S s).chart z K.coe_nonneg
      (fun i j => (hD i j s).trans (by exact_mod_cast hK i j))
  rw [show (S s).φ z = (S s).p from (S s).chart.chart.center] at hcurv
  linarith [hS s]

/-- The curvature bound is fixed before the choice of manifold or Einstein chart. -/
theorem exists_curvature_bound_of_unit_einstein_chart [NeZero (Module.finrank ℝ (Coordinates n))]
    (m L N : ℝ) : ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
        (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (φ : OpenPartialHomeomorph (Coordinates n) M)
        (c : ℝ), IsEllipticChart g m L p 1 φ → HasEinsteinConstantOn g (φ '' ball 0 1) c →
          |c| ≤ N → riemannCurvatureNorm g p ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_uniform_einstein_chart_curvature.{u} (n := n) m L N
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ g p φ c H hE hc
  exact h ⟨M, g, p, φ, H, c, hE, hc⟩

end DifferentialGeometry.HarmonicRadius
