/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.ClosedApproximation
import RicciFlow.Analysis.Heat.Evolving.KernelConservationRetention
import RicciFlow.Analysis.Heat.Evolving.KernelCompositionLimit
import RicciFlow.Analysis.Heat.Evolving.KernelCanonicalRestriction
import RicciFlow.Analysis.Heat.Evolving.KernelPositiveFromLaterPole
import RicciFlow.Analysis.Heat.Evolving.KernelEndpointExtension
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
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u v
variable {E F H H' : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b C : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One canonical complete kernel from the actual retained closed cores. Every
closed-approximation witness and endpoint law is retained; conservation,
composition, strict positivity, canonicality and time restriction are proved
for that same K and the same subsequence. -/
theorem exists_canonical_complete_kernel_from_closed_cores
    {D : RealTimeInterval} (R : SolutionOn (I := I) (M := M) D) (hR : IsSolutionOn R)
    (hn : 0 < Module.finrank ℝ E) (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (R.base.metric t))
    (hg : LocallySmoothOn R.base.metric (Icc a b)) (hC : 0 ≤ C)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J R.base.metric a b (L i) C)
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
        Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (R.base.metric s)) ∧
        (∫ y, K x t y s ∂riemannianVolumeMeasure I M (R.base.metric s)) ≤ 1) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        Integrable (fun x => K x t y s) (riemannianVolumeMeasure I M (R.base.metric t)) ∧
        (∫ x, K x t y s ∂riemannianVolumeMeasure I M (R.base.metric t)) ≤ Real.exp (C * (t - s))) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
        (kernelUncurry K) (kernelDomain M a b) ∧
      KernelSmoothOn (I := I) K a b ∧
      (∀ q ∈ kernelDomain M a b,
        HasDerivWithinAt (fun r => K q.1.2 r q.2.2 q.2.1)
          (laplacian (LeviCivita (R.base.metric q.1.1)) (R.base.metric q.1.1)
            (fun x => K x q.1.1 q.2.2 q.2.1) q.1.2) (Icc q.2.1 b) q.1.1 ∧
        HasDerivWithinAt (fun r => K q.1.2 q.1.1 q.2.2 r)
          (-laplacian (LeviCivita (R.base.metric q.2.1)) (R.base.metric q.2.1)
            (fun y => K q.1.2 q.1.1 y q.2.1) q.2.2 -
            volumeRateWithin R.base.metric a b q.2.1 q.2.2 * kernelUncurry K q) (Icc a q.1.1)
              q.2.1) ∧
      TendstoLocallyUniformlyOn (fun n => kernelUncurry (A (φ n)).pullbackKernel)
        (kernelUncurry K) atTop (kernelDomain M a b) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
          |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (R.base.metric s)) - f x| ≤
            D * (t - s)) ∧
        (∀ s, a ≤ s → s < b → TendstoUniformly
          (fun t x => ∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (R.base.metric s)) f
            (𝓝[Ioc s b] s)) ∧
        (∀ t, a < t → t ≤ b → TendstoUniformly
          (fun s x => ∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (R.base.metric s)) f
          (𝓝[Ico a t] t))) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
          |(∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (R.base.metric t)) - f y| ≤
            RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s)) ∧
        (∀ s, a ≤ s → s < b → TendstoUniformly
          (fun t y => ∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (R.base.metric t)) f
          (𝓝[Ioc s b] s)) ∧
        (∀ t, a < t → t ≤ b → TendstoUniformly
          (fun s y => ∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (R.base.metric t)) f
          (𝓝[Ico a t] t))) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∀ s, a ≤ s → s ≤ b →
          IsHeatSolution R.base.metric s b f (compactDataEvolution R.base.metric K s f) ∧
          ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution R.base.metric K s f t x| ≤ D) ∧
      (∀ Q : Set ((ℝ × M) × (ℝ × M)), IsCompact Q → Q ⊆ kernelDomain M a b →
        ∃ F : Finset ι, Q ⊆ ⋃ i ∈ F, (B i).pointMap '' (B i).observationSet) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        ∃ D : ℝ≥0, ∀ᶠ n in atTop, ∃ hy : y ∈ (A (φ n)).source,
          ∀ x : (A (φ n)).N,
            |(A (φ n)).kernel x t ((A (φ n)).core ⟨y, hy⟩).val s| ≤ D) ∧
      (∀ f : M → ℝ, Continuous f → HasCompactSupport f → ∀ D : ℝ,
        0 ≤ D → (∀ x, |f x| ≤ D) → ∀ s, a ≤ s → ∀ t ∈ Icc s b, ∀ x,
          |compactDataEvolution R.base.metric K s f t x| ≤ D) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∃ D : ℝ, 0 ≤ D ∧
          (∀ r ∈ Icc a b, ∀ x, |laplacian (LeviCivita (R.base.metric r)) (R.base.metric r) f x| ≤
            D) ∧
          (∀ᶠ n in atTop, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
            |(∫ y, (A (φ n)).pullbackKernel x t y s * f y
              ∂riemannianVolumeMeasure I M (R.base.metric s)) - f x| ≤ D * (t - s)) ∧
          (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
            |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (R.base.metric s)) - f x| ≤
              D * (t - s))) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∃ D : ℝ, 0 ≤ D ∧
          (∀ᶠ n in atTop, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
            |(∫ x, (A (φ n)).pullbackKernel x t y s * f x
              ∂riemannianVolumeMeasure I M (R.base.metric t)) - f y| ≤
              RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s)) ∧
          (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
            |(∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (R.base.metric t)) - f y| ≤
              RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s))) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        (∫ y, K x t y s ∂riemannianVolumeMeasure I M (R.base.metric s)) = 1) ∧
      (∀ s r t, a ≤ s → s < r → r < t → t ≤ b → ∀ x y,
        Integrable (fun z => K x t z r * K z r y s) (riemannianVolumeMeasure I M (R.base.metric
          r)) ∧
        K x t y s = ∫ z, K x t z r * K z r y s ∂riemannianVolumeMeasure I M (R.base.metric r)) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 < K x t y s) ∧
      (∀ K' : KernelFunction M,
        ContinuousOn (kernelUncurry K') (kernelDomain M a b) →
        (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
          ∀ s, a ≤ s → s ≤ b →
          IsHeatSolution R.base.metric s b f (compactDataEvolution R.base.metric K' s f) ∧
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution R.base.metric K' s f t x| ≤
            B) →
        EqOn (kernelUncurry K) (kernelUncurry K') (kernelDomain M a b)) ∧
      ∀ c d : ℝ, a ≤ c → d ≤ b → ∀ K' : KernelFunction M,
        ContinuousOn (kernelUncurry K') (kernelDomain M c d) →
        (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
          ∀ s, c ≤ s → s ≤ d →
          IsHeatSolution R.base.metric s d f (compactDataEvolution R.base.metric K' s f) ∧
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s d, ∀ x, |compactDataEvolution R.base.metric K' s f t x| ≤
            B) →
        EqOn (kernelUncurry K) (kernelUncurry K') (kernelDomain M c d) := by
  let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt hn⟩
  obtain ⟨ι, hι, B, φ, K, hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater,
    hsm, heq, hlu, hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier,
    hadjointBarrier⟩ := exists_closed_approximation_kernel_limit hn hab hg hC L A hcover
  have hcφ (Q : Set M) (hQ : IsCompact Q) : ∃ n, ∀ i ≥ n, Q ⊆ interior (L (φ i)) := by
    obtain ⟨n, hn⟩ := hcover Q hQ
    exact ⟨n, fun i hi => hn (φ i) (hi.trans (hφ.id_le i))⟩
  have hforward (s t : ℝ) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) := (heq ((t, x),
    (s, y)) ⟨has, hst, htb⟩).1
  have hinitial : ∀ s ∈ Ico a b, ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∃ B : ℝ, ∀ t ∈ Ioc s b, ∀ x,
        |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (R.base.metric s)) - f x| ≤
          B * (t - s) := by
    intro s hs f hf hc
    obtain ⟨B, _, hb⟩ := (hweakEarlier f hf hc).1
    exact ⟨B, fun t ht x => hb s t hs.1 ht.1 ht.2 x⟩
  obtain ⟨hconserved, _⟩ := exists_conserved_kernel_retention_tests_of_complete R hR
    hslab hregular hcomplete hg (fun i => L (φ i)) (fun i => A (φ i)) hcφ K hsm hlu
    hforward hinitial
  have hpositive := kernel_positive_of_forward_and_later_pole hg K hsm
    (fun s t has hst htb x y => hpos ((t, x), (s, y)) ⟨has, hst, htb⟩)
    hforward (fun s hs y f hf hc => ((hweakLater f hf hc).2.1 s hs.1 hs.2).tendsto_at y)
  refine ⟨ι, hι, B, φ, K, hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater,
    hsm, kernelSmoothOn_of_contMDiffOn hsm, heq, hlu, hweakEarlier, hweakLater,
    hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier, hconserved, ?_, hpositive, ?_, ?_⟩
  · intro s r t has hsr hrt htb x y
    exact kernel_composition_of_conserved_closed_limit hn hg (fun i => L (φ i))
      (fun i => A (φ i)) hcφ K hsm.continuousOn hlu hconserved has hsr hrt htb x y
  · intro K' hK' hU'
    exact kernel_eq_on_of_complete_compactData_solutions R hR hslab hregular hcomplete
      K K' hsm.continuousOn hK' hdata hU'
  · intro c d hac hdb K' hK' hU'
    exact kernel_time_restriction_of_complete_compactData_solutions R hR hac hdb
      hslab hregular hcomplete K K' hsm.continuousOn hK' hdata hU'

end RicciFlow.Analysis.Heat.Evolving
