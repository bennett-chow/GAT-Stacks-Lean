/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoveredKernelCompactData
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelCapBound
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataBound
import RicciFlow.Analysis.Heat.Evolving.SameKernelCompactTestBounds
import RicciFlow.Analysis.Calculus.Compactness.FiniteRelativeNeighborhoodCover
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataSolution
import RicciFlow.Analysis.Heat.Evolving.KernelLimitAdjointEstimate
import RicciFlow.Analysis.Heat.Evolving.UniformPoleFromModulus
import RicciFlow.Analysis.Heat.Evolving.KernelLimitInitialEstimate
import RicciFlow.Analysis.Heat.Evolving.UniformPoleFromInitialBound
import RicciFlow.Analysis.Calculus.Compactness.UniformConvergenceFromImageCover
import RicciFlow.Analysis.Heat.Evolving.KernelIntrinsicEquationsFromCover
import RicciFlow.Analysis.Heat.Evolving.CoveredKernelLimit
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothClosedSets
import RicciFlow.Analysis.Calculus.Compactness.LocalLimitGluing

/-! # One retained kernel limit on a countable family of closed observation boxes -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u v
variable {E F H H' : Type*} {M : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original closed-approximation compactness contract: one subsequence,
one nonnegative original kernel, all mixed observation jets on a relative
neighborhood cover with finite subcovers of every compact original set, both
intrinsic equations and original-volume mass bounds, bounded actual compact-data
heat evolution, common test barriers and both weak pole laws. The same retained
caps have the required whole-cap later-pole bound. This theorem does not assert
mass conservation, composition, strict positivity or canonicality. -/
theorem exists_closed_approximation_kernel_limit
    (hn : 0 < Module.finrank ℝ E) (hab : a < b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 ≤ C)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i)) :
    ∃ (ι : Type v) (_ : Countable ι) (B : ι → KernelObservationBox I M a b)
      (φ : ℕ → ℕ) (K : KernelFunction M), StrictMono φ ∧
      (kernelDomain M a b = ⋃ i, (B i).pointMap '' (B i).observationSet) ∧
      (∀ w ∈ kernelDomain M a b, ∃ i,
        (B i).pointMap '' (B i).observationSet ∈ 𝓝[kernelDomain M a b] w) ∧
      (∀ i, ContDiffOn ℝ ∞ (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet ∧
        TendstoUniformlyOn
          (fun n => kernelUncurry (A (φ n)).pullbackKernel ∘ (B i).pointMap)
          (kernelUncurry K ∘ (B i).pointMap) atTop (B i).observationSet ∧
        ∀ k, TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ k
            (kernelUncurry (A (φ n)).pullbackKernel ∘ (B i).pointMap) (B i).derivativeDomain)
          (iteratedFDerivWithin ℝ k (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet)
          atTop (B i).observationSet) ∧
      (∀ w ∈ kernelDomain M a b, 0 ≤ kernelUncurry K w) ∧
      (∀ w ∈ kernelDomain M a b,
        Tendsto (fun n => kernelUncurry (A (φ n)).pullbackKernel w) atTop
          (𝓝 (kernelUncurry K w))) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s)) ∧
        (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        Integrable (fun x => K x t y s) (riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, K x t y s ∂riemannianVolumeMeasure I M (g t)) ≤ Real.exp (C * (t - s))) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
        (kernelUncurry K) (kernelDomain M a b) ∧
      (∀ q ∈ kernelDomain M a b,
        HasDerivWithinAt (fun r => K q.1.2 r q.2.2 q.2.1)
          (laplacian (LeviCivita (g q.1.1)) (g q.1.1)
            (fun x => K x q.1.1 q.2.2 q.2.1) q.1.2) (Icc q.2.1 b) q.1.1 ∧
        HasDerivWithinAt (fun r => K q.1.2 q.1.1 q.2.2 r)
          (-laplacian (LeviCivita (g q.2.1)) (g q.2.1)
            (fun y => K q.1.2 q.1.1 y q.2.1) q.2.2 -
            volumeRateWithin g a b q.2.1 q.2.2 * kernelUncurry K q) (Icc a q.1.1) q.2.1) ∧
      TendstoLocallyUniformlyOn (fun n => kernelUncurry (A (φ n)).pullbackKernel)
        (kernelUncurry K) atTop (kernelDomain M a b) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
          |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤
            D * (t - s)) ∧
        (∀ s, a ≤ s → s < b → TendstoUniformly
          (fun t x => ∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) f (𝓝[Ioc s b] s)) ∧
        (∀ t, a < t → t ≤ b → TendstoUniformly
          (fun s x => ∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) f
          (𝓝[Ico a t] t))) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
          |(∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)) - f y| ≤
            RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s)) ∧
        (∀ s, a ≤ s → s < b → TendstoUniformly
          (fun t y => ∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)) f
          (𝓝[Ioc s b] s)) ∧
        (∀ t, a < t → t ≤ b → TendstoUniformly
          (fun s y => ∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)) f
          (𝓝[Ico a t] t))) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∀ s, a ≤ s → s ≤ b →
          IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
          ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D) ∧
      (∀ Q : Set ((ℝ × M) × (ℝ × M)), IsCompact Q → Q ⊆ kernelDomain M a b →
        ∃ F : Finset ι, Q ⊆ ⋃ i ∈ F, (B i).pointMap '' (B i).observationSet) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        ∃ D : ℝ≥0, ∀ᶠ n in atTop, ∃ hy : y ∈ (A (φ n)).source,
          ∀ x : (A (φ n)).N,
            |(A (φ n)).kernel x t ((A (φ n)).core ⟨y, hy⟩).val s| ≤ D) ∧
      (∀ f : M → ℝ, Continuous f → HasCompactSupport f → ∀ D : ℝ,
        0 ≤ D → (∀ x, |f x| ≤ D) → ∀ s, a ≤ s → ∀ t ∈ Icc s b, ∀ x,
          |compactDataEvolution g K s f t x| ≤ D) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∃ D : ℝ, 0 ≤ D ∧
          (∀ r ∈ Icc a b, ∀ x, |laplacian (LeviCivita (g r)) (g r) f x| ≤ D) ∧
          (∀ᶠ n in atTop, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
            |(∫ y, (A (φ n)).pullbackKernel x t y s * f y
              ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s)) ∧
          (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
            |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤
              D * (t - s))) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∃ D : ℝ, 0 ≤ D ∧
          (∀ᶠ n in atTop, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
            |(∫ x, (A (φ n)).pullbackKernel x t y s * f x
              ∂riemannianVolumeMeasure I M (g t)) - f y| ≤
              RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s)) ∧
          (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
            |(∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t)) - f y| ≤
              RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s))) := by
  obtain ⟨ι, hι, B, φ, K, hφ, hB, hBn, hK, hpos, hlim, hmass, hmass', hsm, heq,
    hlu, hi, ha, hdata⟩ := exists_covered_kernel_limit_with_compact_data hn hab hg hC L A hcover
  have hcφ (Q : Set M) (hQ : IsCompact Q) : ∃ n, ∀ i ≥ n, Q ⊆ interior (L (φ i)) := by
    obtain ⟨n, hn⟩ := hcover Q hQ
    exact ⟨n, fun i hi => hn (φ i) (hi.trans (hφ.id_le i))⟩
  refine ⟨ι, hι, B, φ, K, hφ, hB, hBn, hK, hpos, hlim, hmass, hmass', hsm, heq,
    hlu, hi, ha, hdata, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ hQD
    exact exists_finite_cover_of_relative_neighborhoods
      (fun i => (B i).pointMap '' (B i).observationSet) hBn hQ hQD
  · intro s t has hst htb y
    exact exists_eventual_uniform_whole_cap_kernel_bound hn hg
      (fun i => L (φ i)) (fun i => A (φ i)) hcφ has hst htb y
  · intro f hf hc D hD hfb s has t ht x
    exact compactDataEvolution_abs_le
      (fun r hr x y => hpos ((r, x), (s, y)) ⟨has, hr.1, hr.2⟩)
      (fun r hr => hmass s r has hr.1 hr.2) hf hc hD hfb ht x
  · intro f hf hc
    exact exists_same_kernel_forward_test_bounds hab hg
      (fun i => L (φ i)) (fun i => A (φ i)) hcφ K hlu hf hc
  · intro f hf hc
    exact exists_same_kernel_adjoint_test_bounds hab hg hC
      (fun i => L (φ i)) (fun i => A (φ i)) hcφ K hlu hf hc

end RicciFlow.Analysis.Heat.Evolving
