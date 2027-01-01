/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.LowDimension
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Uniform Hessian means under a bound on the actual Ricci tensor -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The Hilbert–Schmidt curvature bound implies the local quadratic Ricci lower bound. -/
theorem ricci_lower_on_of_norm_bound (g : SmoothRiemannianMetric I M) {U : Set M} {N : ℝ}
    (h : ∀ y ∈ U, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ N) :
    ricciBoundedBelowOn g U (-N) := by
  intro y hy v
  have hh := abs_apply_le_norm0S g y 2 (metricRicciAt g y) (vec2 (I := I) (x := y) v v)
  rw [metricRicciAt_apply_eq_ricciTensor] at hh
  simp only [Fin.prod_univ_two,vec2,ite_self,Real.mul_self_sqrt (metric_inner_self_nonneg g y v)]
    at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_right (h y hy) (metric_inner_self_nonneg g y v))
  linarith [(abs_le.mp hb).1]

universe u

/-- Theorem 7.20 through the Bochner endpoint, uniformly in the complete manifold, base
point, function and nonnegative power at most two. No lower bound on ball volume is needed. -/
theorem exists_uniform_unit_mean_hessian_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_ : RiemannianMetricComplete g) (p : M) (u : M → ℝ),
      (∀ x ∈ riemannianBallOf g p 2, Real.sqrt (normSq0S g x 2 (metricRicciAt g x))
        ≤ ((n - 1 : ℕ) : ℝ)) →
      ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ u (riemannianBallOf g p 2) →
      (∀ x ∈ riemannianBallOf g p 2, |u x| ≤ 1) →
      (∀ x ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g u x| ≤ 1) →
      ∀ q : ℝ, 0 ≤ q → q ≤ 2 →
        letI : MeasurableSpace M := borel M
        letI : BorelSpace M := ⟨rfl⟩
        (⨍ x in riemannianBallOf g p 1,
          Real.sqrt (normSq0S g x 2 (hessTensorAt g u x)) ^ q
          ∂riemannianVolumeMeasure (𝓡 n) M g) ≤ C := by
  refine ⟨max 1 (subquadraticFactor n), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u hRic hu habs hΔ q hq hq'
  rcases le_or_gt 2 n with hn|hn
  · apply le_trans _ (le_max_right _ _)
    simpa only [finrank_euclideanSpace_fin] using unit_mean_hessian_le_of_exponent_le_two hg
      (by simpa only [finrank_euclideanSpace_fin] using hn) p
      (ricci_lower_on_of_norm_bound g (by simpa only [finrank_euclideanSpace_fin] using hRic))
      hu habs hΔ hq hq'
  · apply le_trans _ (le_max_left _ _)
    exact unit_mean_hessian_le_one_of_dim_le_one
      (by simp only [finrank_euclideanSpace_fin]; omega) p hu hΔ hq

end DifferentialGeometry.PoissonHessian
