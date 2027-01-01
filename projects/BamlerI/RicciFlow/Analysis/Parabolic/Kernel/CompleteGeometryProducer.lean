/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.CompleteProducer
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Canonical complete kernel with original leading Gaussian and diagonal potential limits -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The original complete bounded-curvature Ricci flow produces the same canonical
kernel, induced product embeddings and uniform temporal comparison, and the original
uniform leading Gaussian and both diagonal potential limits. No new kernel,
normalization, estimate or off-slab evolution equation is assumed. -/
theorem exists_canonical_complete_kernel_with_geometric_approximants
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    (hab : a < b) (hn : 0 < Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
    let J := (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)).transContinuousLinearEquiv e
    let C := (Module.finrank ℝ E : ℝ) * (2 * ((Module.finrank ℝ E : ℝ) - 1) * B) / 2
    ∃ (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{v} J g a b (L i) C),
      Monotone L ∧ (∀ i, IsCompact (L i) ∧ IsConnected (L i) ∧ p ∈ L i) ∧
      (∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i)) ∧
      (∀ i, ∃ (j : (A i).N → M × ℝ)
        (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
        (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
        (∀ t, (A i).metric t = immersionInducedMetric
          ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : (A i).N, ∀ v : TangentSpace J x,
          Real.exp (-((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a))) *
            ((A i).metric t).inner x v v ≤
            ((A i).metric s).inner x v v ∧
          ((A i).metric s).inner x v v ≤
            Real.exp ((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a)) *
              ((A i).metric t).inner x v v) ∧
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
      KernelSmoothOn (I := I) K a b ∧
      (∀ q ∈ kernelDomain M a b,
        HasDerivWithinAt (fun r => K q.1.2 r q.2.2 q.2.1)
          (laplacian (LeviCivita (g q.1.1)) (g q.1.1)
            (fun x => K x q.1.1 q.2.2 q.2.1) q.1.2) (Icc q.2.1 b) q.1.1 ∧
        HasDerivWithinAt (fun r => K q.1.2 q.1.1 q.2.2 r)
          (-laplacian (LeviCivita (g q.2.1)) (g q.2.1)
            (fun y => K q.1.2 q.1.1 y q.2.1) q.2.2 -
            volumeRateWithin g a b q.2.1 q.2.2 * kernelUncurry K q) (Icc a q.1.1)
              q.2.1) ∧
      TendstoLocallyUniformlyOn (fun n => kernelUncurry (A (φ n)).pullbackKernel)
        (kernelUncurry K) atTop (kernelDomain M a b) ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
          |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤
            D * (t - s)) ∧
        (∀ s, a ≤ s → s < b → TendstoUniformly
          (fun t x => ∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) f
            (𝓝[Ioc s b] s)) ∧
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
          (∀ r ∈ Icc a b, ∀ x, |laplacian (LeviCivita (g r)) (g r) f x| ≤
            D) ∧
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
              RicciFlow.Analysis.ODE.initialBarrier C D 0 (t - s))) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) = 1) ∧
      (∀ s r t, a ≤ s → s < r → r < t → t ≤ b → ∀ x y,
        Integrable (fun z => K x t z r * K z r y s) (riemannianVolumeMeasure I M (g
          r)) ∧
        K x t y s = ∫ z, K x t z r * K z r y s ∂riemannianVolumeMeasure I M (g r)) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 < K x t y s) ∧
      (∀ K' : KernelFunction M,
        ContinuousOn (kernelUncurry K') (kernelDomain M a b) →
        (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
          ∀ s, a ≤ s → s ≤ b →
          IsHeatSolution g s b f (compactDataEvolution g K' s f) ∧
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K' s f t x| ≤
            B) →
        EqOn (kernelUncurry K) (kernelUncurry K') (kernelDomain M a b)) ∧
      (∀ c d : ℝ, a ≤ c → d ≤ b → ∀ K' : KernelFunction M,
        ContinuousOn (kernelUncurry K') (kernelDomain M c d) →
        (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
          ∀ s, c ≤ s → s ≤ d →
          IsHeatSolution g s d f (compactDataEvolution g K' s f) ∧
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s d, ∀ x, |compactDataEvolution g K' s f t x| ≤
            B) →
        EqOn (kernelUncurry K) (kernelUncurry K') (kernelDomain M c d)) ∧
      (∀ T ∈ Ioc a b, ∀ p : M, ∀ R : ℝ, 0 < R →
        TendstoUniformlyOn
          (fun τ (v : TangentSpace I p) => normalizedTerminalDensity (Module.finrank ℝ E)
            K p T τ (expMap (g T) p (Real.sqrt τ • v)))
          (fun v => Real.exp (-(g T).inner p v v / 4))
          (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | (g T).inner p v v ≤ R ^ 2}) ∧
        DiagonalBoundaryLaw (E := E) K a b := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)).transContinuousLinearEquiv e
  let : J.Boundaryless := RicciFlow.Geometry.Metric.boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt hn⟩
  have hF : Module.finrank ℝ F = Module.finrank ℝ E := by simp [F]
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hF]; exact ne_of_gt hn⟩
  let C := (Module.finrank ℝ E : ℝ) * (2 * ((Module.finrank ℝ E : ℝ) - 1) * B) / 2
  let R : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hR : IsSolutionOn R := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  have hn' : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hn') hB))
    (by norm_num)
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry⟩ :=
    exists_geometric_closed_kernel_cores_of_bounded_ricci_flow p hab hn g hflow hB hRm
  obtain ⟨ι, hι, boxes, φ, K,
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction⟩ :=
    exists_canonical_complete_kernel_from_closed_cores R hR hn hab
      (Subset.refl _) (Subset.refl _) hcomplete hflow.metric_local_extension hC L A hcover
  have hleading := complete_leading_gaussian_of_closed_cores hab hflow.metric_local_extension
    hcomplete L A hcover hKs (fun q hq => (heq q hq).2)
    (fun s t has hst htb x => ⟨(hmass s t has hst htb x).1,
      fun z => hpos ((t, x), (s, z)) ⟨has, hst, htb⟩, hconserved s t has hst htb x⟩)
    (fun t hat htb x f hf hc => ((hweakEarlier f hf hc).2.2 t hat htb).tendsto_at x)
  exact ⟨L, A, hmono, hcores, hcover, hgeometry, ι, hι, boxes, φ, K,
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction, hleading.1, hleading.2⟩

end RicciFlow.Analysis.Heat.Evolving
