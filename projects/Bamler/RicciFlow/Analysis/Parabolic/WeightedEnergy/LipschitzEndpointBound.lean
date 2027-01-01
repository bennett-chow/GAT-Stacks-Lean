/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.LipschitzMovingHeat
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
theorem weighted_heat_energy_endpoint_le_of_locallyLipschitz
    (g : ℝ → SmoothRiemannianMetric I M) {a b k θ : ℝ} (hab : a ≤ b)
    (hg : LocallySmoothOn g (Icc a b))
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x)
    (u du : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    (hs : ∀ r ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r))
    (hheat : ∀ r ∈ Ioo a b, ∀ x,
      du r x = laplacian (LeviCivita (g r)) (g r) (u r) x)
    (hgrad : ∀ r ∈ Ioo a b, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
      (g r).inner x (gradientFun (g r) w x) (gradientFun (g r) w x) ≤ k * w x ^ 2)
    (hvol : ∀ r ∈ Ioo a b, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x, w x ^ 2 * u b x ^ 2 ∂riemannianVolumeMeasure I M (g b)) ≤
      Real.exp ((2 * k + θ) * (b - a)) *
        ∫ x, w x ^ 2 * u a x ^ 2 ∂riemannianVolumeMeasure I M (g a) := by
  have hcont := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hwc : ContinuousOn (fun z : ℝ × M => w z.2) (Icc a b ×ˢ univ) :=
    (hcont.comp continuous_snd).continuousOn
  have hc : ContinuousOn
      (fun r => ∫ x, w x ^ 2 * u r x ^ 2 ∂riemannianVolumeMeasure I M (g r))
      (Icc a b) := by
    apply continuousOn_integral_moving_volume_compact hg (g a)
      (τ := id) continuousOn_id (fun _ h => h)
      (F := fun r x => w x ^ 2 * u r x ^ 2)
      (((hwc.pow 2).mul (hu.pow 2)).congr (fun _ _ => rfl)) isCompact_univ
    intro _ _ x hx
    exact False.elim (hx (mem_univ x))
  apply RicciFlow.Analysis.ODE.le_exp_mul_of_hasDerivAt_le hab hc
  intro r hr
  exact weighted_heat_energy_hasDerivAt_le_of_locallyLipschitz g isOpen_Ioo
    (hg.contMDiffOn.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)) w hw hw0 u du
    (hu.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)) hdu hd hr
    (hs r hr) (hheat r hr) (hgrad r hr) (hvol r hr)

end RicciFlow.Analysis.Parabolic
