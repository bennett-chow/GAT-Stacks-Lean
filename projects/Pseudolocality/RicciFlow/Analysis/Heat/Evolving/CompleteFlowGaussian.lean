/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.CoveredKernelGaussian
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Geometry.Metric.Family.ExhaustingConnectedClosed

/-! # One retained sequence of actual closed kernels on exhausting cores -/
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe uM
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a complete bounded-curvature Ricci flow, the actual closed-core
construction and its same canonical local limit satisfy every rough Gaussian
bound. Original endpoint equations, compact-test laws and closed-box jets are
retained. Conservativeness and Perelman Harnack are not assumed. -/
theorem exists_complete_ricci_flow_kernel_with_rough_gaussian
    (p : M) {a b B : ℝ} (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
    let J := (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)).transContinuousLinearEquiv e
    let κ := ((Module.finrank ℝ E : ℝ) - 1) * B
    let C := (Module.finrank ℝ E : ℝ) * (2 * ((Module.finrank ℝ E : ℝ) - 1) * B) / 2
    let Λ := Real.exp ((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a))
    ∃ (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{uM} J g a b (L i) C),
      Monotone L ∧ (∀ i, IsCompact (L i) ∧ IsConnected (L i) ∧ p ∈ L i) ∧
      (∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i)) ∧
      (∀ i, ∃ (j : (A i).N → M × ℝ)
        (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
        (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
        (∀ t, (A i).metric t = immersionInducedMetric
          ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : (A i).N, ∀ v : TangentSpace J x,
          Real.exp (-((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a))) *
            ((A i).metric t).inner x v v ≤ ((A i).metric s).inner x v v ∧
          ((A i).metric s).inner x v v ≤ Λ * ((A i).metric t).inner x v v) ∧
    ∃ (ι : Type uM) (_ : Countable ι) (B : ι → KernelObservationBox I M a b)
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
        (Module.finrank ℝ E) (κ * (b - a))) κ (b - a)
    let D := U * oneVolumeGaussianFactor (Module.finrank ℝ E) κ (b - a) Λ
    let P := fun x => D *
      Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt (b - a)) *
      (2 * Real.sqrt (b - a)) ^ Module.finrank ℝ E /
      (riemannianVolumeMeasure I M (g b)).real
        (riemannianBallOf (g b) x (Real.sqrt (b - a)))
    0 < U ∧ 0 < D ∧
    (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      (K x t y s ≤ U /
        Real.sqrt ((riemannianVolumeMeasure I M (g b)).real
          (riemannianBallOf (g b) x (Real.sqrt (t - s))) *
        (riemannianVolumeMeasure I M (g b)).real
          (riemannianBallOf (g b) y (Real.sqrt (t - s)))) *
        Real.exp (-(riemannianEDistOf (g b) x y).toReal ^ 2 / (8 * Λ * (t - s)))) ∧
      (K x t y s ≤ D /
        (riemannianVolumeMeasure I M (g b)).real
          (riemannianBallOf (g b) x (Real.sqrt (t - s))) *
        Real.exp (-(riemannianEDistOf (g b) x y).toReal ^ 2 / (16 * Λ * (t - s)))) ∧
      (K x t y s ≤ D /
        (riemannianVolumeMeasure I M (g b)).real
          (riemannianBallOf (g b) y (Real.sqrt (t - s))) *
        Real.exp (-(riemannianEDistOf (g b) x y).toReal ^ 2 / (16 * Λ * (t - s)))) ∧
      (K x t y s ≤ P x * (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g b) x y).toReal ^ 2 / (16 * Λ * (t - s))))) ∧
    (∀ x : M, 0 < P x ∧ ∀ δ : ℝ, 0 < δ → δ ≤ b - a →
      let G := fun y => P x * δ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf (g b) x y).toReal ^ 2 / (16 * Λ * (b - a)))
      Integrable G (riemannianVolumeMeasure I M (g b)) ∧
        ∀ s ∈ Icc a (b - δ), ∀ y : M, K x b y s ≤ G y)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)).transContinuousLinearEquiv e
  let : J.Boundaryless := RicciFlow.Geometry.Metric.boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let κ := ((Module.finrank ℝ E : ℝ) - 1) * B
  let C := (Module.finrank ℝ E : ℝ) * (2 * ((Module.finrank ℝ E : ℝ) - 1) * B) / 2
  let Λ := Real.exp ((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a))
  have hnR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hp : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by linarith
  have hκ : 0 ≤ κ := mul_nonneg hp hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hΛ : 1 ≤ Λ := Real.one_le_exp_iff.mpr (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hB) (sub_pos.mpr hab).le)
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hRic : ricciBoundedBelowOn (g b) univ (-κ) := by
    intro x _ v
    have hv : 0 ≤ (g b).inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((g b).pos x v hv).le
    have hr := (RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm
      (g b) x v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRm b hbb x) hp) hv)
    have hl := (abs_le.mp hr).1
    dsimp only [κ]
    nlinarith only [hl]
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry⟩ :=
    exists_geometric_closed_kernel_cores_of_bounded_ricci_flow p hab (by omega) g hflow hB hRm
  refine ⟨L, A, hmono, hcores, hcover, hgeometry, ?_⟩
  have hg (i) := hgeometry i
  apply exists_covered_kernel_limit_with_geometric_gaussian L A hcover
    (fun i => by
      obtain ⟨j, hj, c, hgraph, hind, _⟩ := hg i
      exact ⟨j, hj, c, hgraph, hind⟩)
    b (hcomplete b hbb) hn (by simpa [F] using hn) hΛ hC hκ
    hflow.metric_local_extension hab le_rfl
  · intro i v hv z w
    obtain ⟨_, _, _, _, _, hcomp⟩ := hg i
    exact (hcomp b hbb v hv z w).2
  · intro i v hv z w
    obtain ⟨_, _, _, _, _, hcomp⟩ := hg i
    exact (hcomp v hv b hbb z w).2
  · exact hRic

end RicciFlow.Analysis.Heat.Evolving
