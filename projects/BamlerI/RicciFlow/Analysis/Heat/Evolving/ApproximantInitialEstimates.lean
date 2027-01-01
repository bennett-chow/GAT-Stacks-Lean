/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactInitialEstimate
import RicciFlow.Geometry.Metric.Family.ApproximantTestBounds

/-! # One original compact-data barrier for the same actual closed kernels -/

noncomputable section
open Set Function Manifold DifferentialGeometry
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual reviewed kernels on the retained approximants share one original
compact-data barrier constant for each fixed original compact smooth test, at
every original initial time and all later times through the final slice. -/
theorem exists_uniform_approximant_kernel_initial_estimate
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b))
    {N : ℕ → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H' (N i)]
    [∀ i, IsManifold J ∞ (N i)] [∀ i, T2Space (N i)] [∀ i, CompactSpace (N i)]
    (G : ∀ i, ℝ → SmoothRiemannianMetric J (N i))
    (U : ℕ → TopologicalSpace.Opens M) (V : ∀ i, TopologicalSpace.Opens (N i))
    (Φ : ∀ i, Diffeomorph I J (U i) (V i) ∞)
    (hmetric : ∀ i, ∀ t ∈ Icc a b,
      Diffeomorph.pullbackMetricCross ((G i t).restrictOpen (V i)) (Φ i) =
        (g t).restrictOpen (U i))
    (hcover : ∀ L : Set M, IsCompact L → ∃ k, ∀ i ≥ k, L ⊆ U i)
    (K : ∀ i, KernelFunction (N i)) (hK : ∀ i, IsEvolvingHeatKernel (G i) a b (K i))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ k, ∀ i ≥ k,
      let q := (Subtype.val : V i → N i).extend (fun y : V i => f ((Φ i).symm y).val) 0
      ∀ s ∈ Ico a b, ∀ t ∈ Icc s b, ∀ y,
        |kernelEvolution (G i) (K i) s q t y - q y| ≤ A * (t - s) := by
  obtain ⟨A, hA, k, htest⟩ := exists_uniform_approximant_test_laplacian_bound
    g isCompact_Icc (uniqueDiffOn_Icc hab) hg G U V Φ hmetric hcover hf hc
  refine ⟨A, hA, k, fun i hi => ?_⟩
  have hq := htest i hi
  dsimp only
  intro s hs
  apply kernelEvolution_initial_test_error_bound (G i) (hK i) hs
    (hq.1.of_le (by decide))
  exact hq.2.2.2.2
end RicciFlow.Analysis.Heat.Evolving
