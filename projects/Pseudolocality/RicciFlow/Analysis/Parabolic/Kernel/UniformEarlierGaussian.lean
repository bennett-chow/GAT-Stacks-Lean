/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.FixedPoleGaussian
import RicciFlow.Analysis.Integration.ActualUniformGaussianMajorant
import RicciFlow.Analysis.Parabolic.Kernel.FixedPoleGeometry
import RicciFlow.Analysis.Parabolic.Kernel.OneVolumeGeometry

/-! # Fixed-pole dimensional bound for the actual evolving heat kernel -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Moser
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩






/-- One explicit integrable Gaussian dominates the actual fixed-terminal-pole
kernel on the entire original earlier-time window, including its initial face.
The displayed uniform local Sobolev producer is the remaining analytic input. -/
theorem kernel_uniform_earlier_gaussian_of_uniform_local_sobolev
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (x : M)
    {Λ θ S H₀ δ : ℝ} (hab : a < b) (horizon : b - a ≤ H₀)
    (hδ : 0 < δ) (hδgap : δ ≤ b - a)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (hsob : ∀ o : M, ∀ r : ℝ, 0 < r → r ^ 2 ≤ H₀ → ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x) ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (hlower : ∀ v ∈ Icc a b, ∀ z, ∀ w : TangentSpace I z,
      q.inner z w w ≤ Λ * (g v).inner z w w)
    (hupper : ∀ v ∈ Icc a b, ∀ z, ∀ w : TangentSpace I z,
      (g v).inner z w w ≤ Λ * q.inner z w w)
    (hvol : ∀ v ∈ Ioo a b, ∀ z, |(1 / 2) * traceTimeDerivMetric I g v z| ≤ θ)
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn q univ (-κ)) :
    let C := ((uniformGaussianConstant n (Module.finrank ℝ E) Λ θ S κ H₀ *
      oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ) *
      Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
      (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
      (riemannianVolumeMeasure I M q).real (riemannianBallOf q x (Real.sqrt H₀)))
    let G := fun y => C * δ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (16 * Λ * H₀))
    0 < C ∧ Integrable G (riemannianVolumeMeasure I M q) ∧
      ∀ s ∈ Icc a (b - δ), ∀ y : M, K x b y s ≤ G y := by
  let : PreconnectedSpace M := hkernel.preconnectedSpace hab
  let : ConnectedSpace M := ⟨⟨x⟩⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let C := ((uniformGaussianConstant n (Module.finrank ℝ E) Λ θ S κ H₀ *
    oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ) *
    Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
    (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
    (riemannianVolumeMeasure I M q).real (riemannianBallOf q x (Real.sqrt H₀)))
  have hH : 0 < H₀ := (sub_pos.mpr hab).trans_le horizon
  have hc := RiemannianMetricComplete.of_compact q
  have hV := riemannian_ball_volume_pos_of_compact_enclosure q x
    (Real.sqrt_pos.mpr hH) le_rfl (hc.closedEBall_isCompact x (Real.sqrt H₀))
  have hΛpos := zero_lt_one.trans_le hΛ
  have hU := uniformGaussianConstant_pos n (Module.finrank ℝ E) (θ := θ) (S := S)
    hΛpos hdim hκ hH.le
  have hF := oneVolumeGaussianFactor_pos (Module.finrank ℝ E) κ H₀ Λ
  have hC : 0 < C := by dsimp only [C]; positivity
  have hm := RicciFlow.Analysis.Integration.actual_uniform_integrable_gaussian_majorant
    q hc hdim x hκ hC.le (by positivity : 0 < 16 * Λ) hδ (hδgap.trans horizon)
    (fun z v => hRic z (mem_univ z) v)
  refine ⟨hC, hm.1, ?_⟩
  intro s hs y
  have hst : s < b := by linarith [hs.2]
  have htime : b - s ≤ H₀ := by linarith [hs.1]
  have hk := kernel_fixed_pole_gaussian_of_uniform_local_sobolev hkernel hg q n hn x y htime
    hΛ hθ hS hs.1 hst le_rfl hsob
    (fun v hv => hlower v ⟨hs.1.trans hv.1, hv.2⟩)
    (fun v hv => hupper v ⟨hs.1.trans hv.1, hv.2⟩)
    (fun v hv => hvol v ⟨hs.1.trans_lt hv.1, hv.2⟩) hdim hκ hRic
  exact hk.trans (hm.2 (b - s) ⟨by linarith [hs.2], htime⟩ y)

end RicciFlow.Analysis.Heat.Evolving
