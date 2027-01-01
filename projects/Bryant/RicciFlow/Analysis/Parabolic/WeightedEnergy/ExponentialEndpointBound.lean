/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.ExponentialWeight
import RicciFlow.Analysis.ODE.ClosedIntervalGrowth
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests

/-! # Sharp weighted energy through the actual initial and terminal slices -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted energy propagates from the actual initial data, requiring only
continuity there and the heat equation in the open time interval. The sharp
coefficient and the original changing volume are retained at both endpoints,
with a nonnegative locally Lipschitz weight and an almost-everywhere gradient bound. -/
theorem exponential_weighted_heat_energy_endpoint_le
    (g : ℝ → SmoothRiemannianMetric I M) {a b k θ : ℝ} (hab : a ≤ b)
    (hg : LocallySmoothOn g (Icc a b))
    (ψ : M → ℝ)
    (hψ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (ψ ∘ (extChartAt I α).symm))
    (u du : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    (hs : ∀ r ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r))
    (hheat : ∀ r ∈ Ioo a b, ∀ x,
      du r x = laplacian (LeviCivita (g r)) (g r) (u r) x)
    (hgrad : ∀ r ∈ Ioo a b, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
      (g r).inner x (gradientFun (g r) ψ x) (gradientFun (g r) ψ x) ≤ k)
    (hvol : ∀ r ∈ Ioo a b, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x, Real.exp (2 * ψ x) * u b x ^ 2 ∂riemannianVolumeMeasure I M (g b)) ≤
      Real.exp ((2 * k + θ) * (b - a)) *
        ∫ x, Real.exp (2 * ψ x) * u a x ^ 2 ∂riemannianVolumeMeasure I M (g a) := by
  have h := weighted_heat_energy_endpoint_le_of_locallyLipschitz g hab hg
    (fun x => Real.exp (ψ x)) (chart_locallyLipschitz_exp hψ)
    (fun x => (Real.exp_pos _).le) u du hu hdu hd hs hheat
    (fun r hr => ae_gradient_exp_bound (g r) hψ (hgrad r hr)) hvol
  have he (x : M) : Real.exp (ψ x) ^ 2 = Real.exp (2 * ψ x) := by
    rw [two_mul, Real.exp_add, pow_two]
  simpa only [he] using h

end RicciFlow.Analysis.Parabolic
