/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedGaussianEstimates
import RicciFlow.Analysis.Heat.Evolving.CoveredKernelPoleLaws
import RicciFlow.Analysis.Integration.ActualUniformGaussianMajorant
import RicciFlow.Analysis.Parabolic.Kernel.FixedPoleGeometry
import RicciFlow.Analysis.Parabolic.Kernel.OneVolumeGeometry
import RicciFlow.Analysis.Sobolev.LocalGeometry.StandardScale

/-! # A uniform integrable earlier-time majorant for the retained kernel -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u v
variable {E F H H' : Type*} {M : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical covered limit retains all closed-box jets, original endpoint
PDEs, both mass bounds and compact-test pole laws, and now all rough Gaussian
consequences. One subsequence and one kernel are used throughout. -/
theorem exists_covered_kernel_limit_with_geometric_gaussian
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (hgeometry : ∀ i, ∃ (j : (A i).N → M × ℝ)
      (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
      (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
      ∀ v, (A i).metric v = immersionInducedMetric
        ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ : ℝ) (hc : RiemannianMetricComplete (g σ))
    (hn : 2 ≤ Module.finrank ℝ E) (hdim : 2 ≤ Module.finrank ℝ F)
    {Λ H₀ κ : ℝ} (hΛ : 1 ≤ Λ) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b))
    (hab : a < b) (horizon : b - a ≤ H₀)
    (hlower : ∀ i, ∀ v ∈ Icc a b, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric σ).inner z w w ≤ Λ * ((A i).metric v).inner z w w)
    (hupper : ∀ i, ∀ v ∈ Icc a b, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric v).inner z w w ≤ Λ * ((A i).metric σ).inner z w w)
    (hRic : ricciBoundedBelowOn (g σ) univ (-κ)) :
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
    (let U := uniformGaussianConstant
      (RicciFlow.Analysis.Sobolev.localSobolevDimension (Module.finrank ℝ E))
      (Module.finrank ℝ F) Λ C
      (RicciFlow.Analysis.Sobolev.uniformLocalSobolevCoefficient
        (Module.finrank ℝ E) (κ * H₀)) κ H₀
    let D := U * oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ
    let P := fun x => D *
      Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
      (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
      (riemannianVolumeMeasure I M (g σ)).real
        (riemannianBallOf (g σ) x (Real.sqrt H₀))
    0 < U ∧ 0 < D ∧
    (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      (K x t y s ≤ U /
        Real.sqrt ((riemannianVolumeMeasure I M (g σ)).real
          (riemannianBallOf (g σ) x (Real.sqrt (t - s))) *
        (riemannianVolumeMeasure I M (g σ)).real
          (riemannianBallOf (g σ) y (Real.sqrt (t - s)))) *
        Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (8 * Λ * (t - s)))) ∧
      (K x t y s ≤ D /
        (riemannianVolumeMeasure I M (g σ)).real
          (riemannianBallOf (g σ) x (Real.sqrt (t - s))) *
        Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (16 * Λ * (t - s)))) ∧
      (K x t y s ≤ D /
        (riemannianVolumeMeasure I M (g σ)).real
          (riemannianBallOf (g σ) y (Real.sqrt (t - s))) *
        Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (16 * Λ * (t - s)))) ∧
      (K x t y s ≤ P x * (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (16 * Λ * (t - s))))) ∧
    (∀ x : M, 0 < P x ∧ ∀ δ : ℝ, 0 < δ → δ ≤ b - a →
      let G := fun y => P x * δ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (16 * Λ * H₀))
      Integrable G (riemannianVolumeMeasure I M (g σ)) ∧
        ∀ s ∈ Icc a (b - δ), ∀ y : M, K x b y s ≤ G y)) := by
  obtain ⟨ι, hι, B, φ, K, hφ, hB, hBn, hK, hpos, hlim, hmass, hmass', hsm, heq,
    hlu, hi, hi'⟩ := exists_covered_kernel_limit_with_pole_laws (by omega) hab hg hC L A hcover
  refine ⟨ι, hι, B, φ, K, hφ, hB, hBn, hK, hpos, hlim, hmass, hmass', hsm, heq,
    hlu, hi, hi', ?_⟩
  exact retained_kernel_geometric_gaussian_estimates L A hcover hgeometry σ hc K φ hφ hlim
    hn hdim hΛ hC hκ hab horizon hlower hupper hRic

end RicciFlow.Analysis.Heat.Evolving
