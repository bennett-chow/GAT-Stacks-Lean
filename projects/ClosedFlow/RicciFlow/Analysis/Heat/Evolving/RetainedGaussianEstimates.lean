/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedUniformEarlierGaussian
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
universe u
variable {E F H H' M : Type*}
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

/-- All rough Gaussian consequences for one fixed original retained kernel.
Every estimate refers to the same K, original reference geometry and subsequence.
No mass equality or Harnack estimate is an input. -/
theorem retained_kernel_geometric_gaussian_estimates
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (hgeometry : ∀ i, ∃ (j : (A i).N → M × ℝ)
      (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
      (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
      ∀ v, (A i).metric v = immersionInducedMetric
        ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ : ℝ) (hc : RiemannianMetricComplete (g σ))
    (K : KernelFunction M) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlimit : ∀ w ∈ kernelDomain M a b,
      Tendsto (fun i => kernelUncurry (A (φ i)).pullbackKernel w) atTop
        (𝓝 (kernelUncurry K w)))
    (hn : 2 ≤ Module.finrank ℝ E) (hdim : 2 ≤ Module.finrank ℝ F)
    {Λ H₀ κ : ℝ} (hΛ : 1 ≤ Λ) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hab : a < b) (horizon : b - a ≤ H₀)
    (hlower : ∀ i, ∀ v ∈ Icc a b, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric σ).inner z w w ≤ Λ * ((A i).metric v).inner z w w)
    (hupper : ∀ i, ∀ v ∈ Icc a b, ∀ z, ∀ w : TangentSpace J z,
      ((A i).metric v).inner z w w ≤ Λ * ((A i).metric σ).inner z w w)
    (hRic : ricciBoundedBelowOn (g σ) univ (-κ)) :
    let U := uniformGaussianConstant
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
        ∀ s ∈ Icc a (b - δ), ∀ y : M, K x b y s ≤ G y) := by
  dsimp only
  have hU := uniformGaussianConstant_pos
    (RicciFlow.Analysis.Sobolev.localSobolevDimension (Module.finrank ℝ E))
    (Module.finrank ℝ F) (θ := C)
    (S := RicciFlow.Analysis.Sobolev.uniformLocalSobolevCoefficient
      (Module.finrank ℝ E) (κ * H₀))
    (zero_lt_one.trans_le hΛ) hdim hκ ((sub_pos.mpr hab).le.trans horizon)
  refine ⟨hU, mul_pos hU (oneVolumeGaussianFactor_pos _ _ _ _), ?_, ?_⟩
  · intro s t has hst htb x y
    have ht : t - s ≤ H₀ := by linarith
    have hl (i) (v) (hv : v ∈ Icc s t) :=
      hlower i v ⟨has.trans hv.1, hv.2.trans htb⟩
    have hu (i) (v) (hv : v ∈ Icc s t) :=
      hupper i v ⟨has.trans hv.1, hv.2.trans htb⟩
    have hlim := hlimit ((t, x), (s, y)) ⟨has, hst, htb⟩
    have htwo := gaussian_bound_of_geometry_retained_subsequence L A hcover hgeometry σ hc
      x y φ hφ hlim hn hdim hΛ hC hκ has hst htb ht hl hu
      (fun o _ => ricciBoundedBelowOn_mono (subset_univ _) hRic)
    have hone := one_volume_gaussian_of_geometry_retained_subsequence L A hcover hgeometry σ hc
      x y φ hφ hlim hn hdim hΛ hC hκ has hst htb ht hl hu hRic
    have hfixed := fixed_pole_gaussian_of_geometry_retained_subsequence L A hcover hgeometry σ hc
      x y φ hφ hlim hn hdim hΛ hC hκ has hst htb ht hl hu hRic
    exact ⟨htwo, hone.1, hone.2, hfixed⟩
  · intro x
    have hex (δ : ℝ) (hδ : 0 < δ) (hδgap : δ ≤ b - a) :=
      uniform_earlier_gaussian_of_geometry_retained_subsequence L A hcover hgeometry σ hc
        x K φ hφ (fun s hs y => hlimit ((b, x), (s, y))
          ⟨hs.1, by linarith [hs.2], le_rfl⟩)
        hn hdim hΛ hC hκ hab horizon hδ hδgap hlower hupper hRic
    exact ⟨(hex (b - a) (sub_pos.mpr hab) le_rfl).1,
      fun δ hδ hδgap => (hex δ hδ hδgap).2⟩

end RicciFlow.Analysis.Heat.Evolving
