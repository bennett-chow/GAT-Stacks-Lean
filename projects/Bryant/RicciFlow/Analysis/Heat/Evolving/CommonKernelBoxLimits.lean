/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBoxBounds
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothClosedSets
import RicciFlow.Analysis.Calculus.Compactness.LocalLimitGluing

/-! # One retained kernel limit on a countable family of closed observation boxes -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {ι E F H H' M : Type*} [Countable ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}

/-- The retained closed kernels have one subsequence and one nonnegative scalar
limit on any countable family of observation boxes. All actual within-jets
converge through every closed face; overlap agreement follows from the same
original scalar sequence. Covering the full kernel domain is a separate input. -/
theorem exists_common_kernel_box_limits
    (B : ι → KernelObservationBox I M a b) (hn : 0 < Module.finrank ℝ E)
    (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ K : Set M, IsCompact K → ∃ n, ∀ i ≥ n, K ⊆ interior (L i)) :
    ∃ (φ : ℕ → ℕ) (K : KernelFunction M), StrictMono φ ∧
      (∀ i, ContDiffOn ℝ ∞ (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet ∧
        TendstoUniformlyOn
          (fun n => kernelUncurry (A (φ n)).pullbackKernel ∘ (B i).pointMap)
          (kernelUncurry K ∘ (B i).pointMap) atTop (B i).observationSet ∧
        ∀ k, TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ k
            (kernelUncurry (A (φ n)).pullbackKernel ∘ (B i).pointMap) (B i).derivativeDomain)
          (iteratedFDerivWithin ℝ k (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet)
          atTop (B i).observationSet) ∧
      ∀ w ∈ ⋃ i, (B i).pointMap '' (B i).observationSet, 0 ≤ kernelUncurry K w := by
  have hb (i : ι) := (B i).eventual_smoothness_and_bounds hn hg L A hcover
  obtain ⟨φ, v, hφ, hv⟩ := exists_common_smooth_closed_set_limits
    (fun i => (B i).derivativeDomain) (fun i => (B i).observationSet)
    (fun i => (B i).uniqueDiffOn_derivativeDomain) (fun i => (B i).convex_observationSet)
    (fun i => (B i).isCompact_observationSet) (fun i => (B i).uniqueDiffOn_observationSet)
    (fun i => (B i).observationSet_subset_derivativeDomain)
    (fun i => (B i).closure_interior_observationSet)
    (fun i n => kernelUncurry (A n).pullbackKernel ∘ (B i).pointMap)
    (fun i => (hb i).1) (fun i => (hb i).2)
  obtain ⟨k, hk⟩ := exists_global_limit_of_local_uniform_limits
    (fun n => kernelUncurry (A (φ n)).pullbackKernel) (fun i => (B i).pointMap)
    (fun i => (B i).observationSet) v (fun i => (hv i).2.1)
  let K : KernelFunction M := fun x t y s => k ((t, x), (s, y))
  refine ⟨φ, K, hφ, ?_, ?_⟩
  · intro i
    refine ⟨(hv i).1.congr (hk i).1, (hk i).2, ?_⟩
    intro n
    exact ((hv i).2.2 n).congr_right (fun w hw =>
      iteratedFDerivWithin_congr (hk i).1.symm hw n)
  · apply nonnegative_of_local_uniform_limits
      (fun n => kernelUncurry (A (φ n)).pullbackKernel) (fun i => (B i).pointMap)
      (fun i => (B i).observationSet) k (fun i => (hk i).2)
    intro i
    apply Filter.Eventually.of_forall
    intro n w hw
    have hp := (B i).pointMap_mem_kernelDomain hw
    exact (A (φ n)).pullbackKernel_nonneg hp.1 hp.2.1 hp.2.2 _ _

end RicciFlow.Analysis.Heat.Evolving
