/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.OneVolumeGaussian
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






/-- The actual kernel has the dimensional fixed-pole Gaussian upper bound,
with one actual reference ball volume in its coefficient and no injectivity
or curvature-derivative assumptions. The geometric Sobolev input remains explicit. -/
theorem kernel_fixed_pole_gaussian_of_uniform_local_sobolev
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (x y : M)
    {Λ θ S H₀ : ℝ} (horizon : t - s ≤ H₀)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hsob : ∀ o : M, ∀ r : ℝ, 0 < r → r ^ 2 ≤ H₀ → ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x) ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (hlower : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace I z,
      q.inner z w w ≤ Λ * (g v).inner z w w)
    (hupper : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace I z,
      (g v).inner z w w ≤ Λ * q.inner z w w)
    (hvol : ∀ v ∈ Ioo s t, ∀ z, |(1 / 2) * traceTimeDerivMetric I g v z| ≤ θ)
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn q univ (-κ)) :
    K x t y s ≤
      ((uniformGaussianConstant n (Module.finrank ℝ E) Λ θ S κ H₀ *
        oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ) *
        Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
        (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q x (Real.sqrt H₀))) *
      (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (16 * Λ * (t - s))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hΛpos := zero_lt_one.trans_le hΛ
  have hC := (uniformGaussianConstant_pos n (Module.finrank ℝ E) (θ := θ) (S := S)
    hΛpos hdim hκ (hτ.le.trans horizon)).le
  have hone := (kernel_one_volume_gaussian_of_uniform_local_sobolev hkernel hg q n hn x y
    horizon hΛ hθ hS has hst htb hsob hlower hupper hvol hdim hκ hRic).1
  exact geometric_fixed_pole_gaussian q (RiemannianMetricComplete.of_compact q) hdim x y
    hκ hτ horizon (mul_nonneg hC (oneVolumeGaussianFactor_pos _ _ _ _).le)
    (fun z _ v => hRic z (mem_univ z) v) hone

end RicciFlow.Analysis.Heat.Evolving
