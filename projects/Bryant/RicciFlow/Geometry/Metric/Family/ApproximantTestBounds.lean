/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactTestLaplacianBound
import RicciFlow.Geometry.Metric.CoreTestLaplacian

/-! # One original test bound on every sufficiently large actual approximant -/

noncomputable section
open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric.Family
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Each fixed original compact smooth test supplies one nonnegative Laplacian
bound for all original times and all sufficiently late actual approximants. The
transported tests are the same canonical core zero extensions. -/
theorem exists_uniform_approximant_test_laplacian_bound
    (g : ℝ → SmoothRiemannianMetric I M) {T : Set ℝ}
    (hT : IsCompact T) (hTdiff : UniqueDiffOn ℝ T) (hg : LocallySmoothOn g T)
    {N : ℕ → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H' (N i)]
    [∀ i, IsManifold J ∞ (N i)] [∀ i, T2Space (N i)]
    (G : ∀ i, ℝ → SmoothRiemannianMetric J (N i))
    (U : ℕ → TopologicalSpace.Opens M) (V : ∀ i, TopologicalSpace.Opens (N i))
    (Φ : ∀ i, Diffeomorph I J (U i) (V i) ∞)
    (hmetric : ∀ i, ∀ t ∈ T,
      Diffeomorph.pullbackMetricCross ((G i t).restrictOpen (V i)) (Φ i) =
        (g t).restrictOpen (U i))
    (hcover : ∀ L : Set M, IsCompact L → ∃ k, ∀ i ≥ k, L ⊆ U i)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ k, ∀ i ≥ k,
      let q := (Subtype.val : V i → N i).extend (fun y : V i => f ((Φ i).symm y).val) 0
      ContMDiff J 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ V i ∧
        (∀ x : U i, q (Φ i x).val = f x.val) ∧
        ∀ t ∈ T, ∀ y, |laplacian (LeviCivita (G i t)) (G i t) q y| ≤ A := by
  obtain ⟨A, hA, hbound⟩ :=
    exists_uniform_abs_laplacian_bound_of_compact_test g hT hTdiff hg hf hc
  obtain ⟨k, hk⟩ := hcover (tsupport f) hc
  refine ⟨A, hA, k, fun i hi => ?_⟩
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport
    (U i) (V i) (Φ i) hf hc (hk i hi)
  refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, fun t ht => ?_⟩
  exact RicciFlow.Geometry.Metric.abs_laplacian_core_test_transport_le
    (g t) (G i t) (U i) (V i) (Φ i) (hmetric i t ht) hf hc (hk i hi) hA (hbound t ht)
end RicciFlow.Geometry.Metric.Family
