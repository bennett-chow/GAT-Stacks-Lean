/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedFixedPoleGaussian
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

/-- One explicit integrable Gaussian controls the same retained kernel for
all earlier times separated from the terminal time, including the initial face.
Its coefficient retains the actual fixed-pole reference-ball volume. -/
theorem uniform_earlier_gaussian_of_geometry_retained_subsequence
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (hgeometry : ∀ i, ∃ (j : (A i).N → M × ℝ)
      (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j) (c : ℝ),
      (∀ x : (A i).source, j ((A i).core x).val = (x.val, c)) ∧
      ∀ v, (A i).metric v = immersionInducedMetric
        ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ : ℝ) (hc : RiemannianMetricComplete (g σ))
    {Λ H₀ κ δ : ℝ} (x : M) (K : KernelFunction M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlimit : ∀ s ∈ Icc a (b - δ), ∀ y : M,
      Tendsto (fun i => (A (φ i)).pullbackKernel x b y s) atTop (𝓝 (K x b y s)))
    (hn : 2 ≤ Module.finrank ℝ E) (hdim : 2 ≤ Module.finrank ℝ F)
    (hΛ : 1 ≤ Λ) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hab : a < b) (horizon : b - a ≤ H₀) (hδ : 0 < δ) (hδgap : δ ≤ b - a)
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
    let P := D *
      Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
      (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
      (riemannianVolumeMeasure I M (g σ)).real
        (riemannianBallOf (g σ) x (Real.sqrt H₀))
    let G := fun y => P * δ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(riemannianEDistOf (g σ) x y).toReal ^ 2 / (16 * Λ * H₀))
    0 < P ∧ Integrable G (riemannianVolumeMeasure I M (g σ)) ∧
      ∀ s ∈ Icc a (b - δ), ∀ y : M, K x b y s ≤ G y := by
  let : ConnectedSpace M := ⟨⟨x⟩⟩
  let U := uniformGaussianConstant
    (RicciFlow.Analysis.Sobolev.localSobolevDimension (Module.finrank ℝ E))
    (Module.finrank ℝ F) Λ C
    (RicciFlow.Analysis.Sobolev.uniformLocalSobolevCoefficient
      (Module.finrank ℝ E) (κ * H₀)) κ H₀
  let P := (U * oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ) *
    Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
    (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
    (riemannianVolumeMeasure I M (g σ)).real
      (riemannianBallOf (g σ) x (Real.sqrt H₀))
  have hH : 0 < H₀ := (sub_pos.mpr hab).trans_le horizon
  have hV := riemannian_ball_volume_pos_of_compact_enclosure (g σ) x
    (Real.sqrt_pos.mpr hH) le_rfl (hc.closedEBall_isCompact x (Real.sqrt H₀))
  have hU : 0 < U := uniformGaussianConstant_pos _ _
    (zero_lt_one.trans_le hΛ) hdim hκ hH.le
  have hF := oneVolumeGaussianFactor_pos (Module.finrank ℝ E) κ H₀ Λ
  have hP : 0 < P := by dsimp only [P]; positivity
  have hm := RicciFlow.Analysis.Integration.actual_uniform_integrable_gaussian_majorant
    (g σ) hc hn x hκ hP.le (by positivity : 0 < 16 * Λ) hδ (hδgap.trans horizon)
    (fun z v => hRic z (mem_univ z) v)
  refine ⟨hP, hm.1, ?_⟩
  intro s hs y
  have hst : s < b := by linarith [hs.2]
  have ht : b - s ≤ H₀ := by linarith [hs.1]
  have hk := fixed_pole_gaussian_of_geometry_retained_subsequence L A hcover hgeometry
    σ hc x y φ hφ (hlimit s hs y) hn hdim hΛ hC hκ hs.1 hst le_rfl ht
    (fun i v hv => hlower i v ⟨hs.1.trans hv.1, hv.2⟩)
    (fun i v hv => hupper i v ⟨hs.1.trans hv.1, hv.2⟩) hRic
  exact hk.trans (hm.2 (b - s) ⟨by linarith [hs.2], ht⟩ y)

end RicciFlow.Analysis.Heat.Evolving
