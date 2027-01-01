/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.UniformLocalSobolevGaussian
import RicciFlow.Analysis.Sobolev.LocalGeometry.StandardScale

/-! # Actual evolving Gaussian upper bound from geometric hypotheses -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual closed evolving kernel obeys the uniform two-volume Gaussian
bound from reference Ricci control, metric comparison and volume-rate control.
The local Sobolev input is now produced internally from the same geometry. -/
theorem kernel_gaussian_of_reference_geometry
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E) (x y : M)
    {Λ θ κ H₀ : ℝ} (horizon : t - s ≤ H₀)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hlower : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace I z,
      q.inner z w w ≤ Λ * (g v).inner z w w)
    (hupper : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace I z,
      (g v).inner z w w ≤ Λ * q.inner z w w)
    (hvol : ∀ v ∈ Ioo s t, ∀ z, |(1 / 2) * traceTimeDerivMetric I g v z| ≤ θ)
    (hRic : ricciBoundedBelowOn q univ (-κ)) :
    K x t y s ≤
      uniformGaussianConstant (localSobolevDimension (Module.finrank ℝ E))
        (Module.finrank ℝ E) Λ θ
        (uniformLocalSobolevCoefficient (Module.finrank ℝ E) (κ * H₀)) κ H₀ /
      Real.sqrt ((riemannianVolumeMeasure I M q).real (riemannianBallOf q x (Real.sqrt (t - s))) *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q y (Real.sqrt (t - s)))) *
      Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * (t - s))) := by
  apply kernel_gaussian_of_uniform_local_sobolev hkernel hg q _
    (localSobolevDimension_bounds hn).1 x y horizon hΛ hθ
    (uniformLocalSobolevCoefficient_pos _ _).le has hst htb
  · intro o r hr hs f hf hfc hfs
    exact local_sobolev_standard_scale q (RiemannianMetricComplete.of_compact q)
      hn hκ hr hs o (ricciBoundedBelowOn_mono (subset_univ _) hRic) hf hfc hfs
  · exact hlower
  · exact hupper
  · exact hvol
  · exact hn
  · exact hκ
  · exact hRic

end RicciFlow.Analysis.Heat.Evolving
