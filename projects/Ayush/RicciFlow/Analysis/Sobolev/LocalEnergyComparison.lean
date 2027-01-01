/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.LocalMetricComparison
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Geometry.Operator.MetricComparison

/-! # Reference-metric comparison of actual local gradient energy -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two-sided metric comparison only on the compact test support gives an
explicit bound for its actual reference gradient energy. This transfers the
full dissipation to the fixed metric without derivative bounds. -/
theorem compact_gradient_energy_le_of_metric_comparison
    (g q : SmoothRiemannianMetric I M) {C L : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (f ∘ (extChartAt I α).symm)) (hc : HasCompactSupport f)
    (hlower : ∀ x ∈ tsupport f, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * g.inner x v v)
    (hupper : ∀ x ∈ tsupport f, ∀ v : TangentSpace I x,
      g.inner x v v ≤ L * q.inner x v v) :
    (∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
      ∂riemannianVolumeMeasure I M q) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * L *
        (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
          ∂riemannianVolumeMeasure I M g) := by
  apply (Integration.Measure.integral_le_of_local_metric_comparison g q hC hL hlower
    (measurable_inner_gradientFun q f f).aestronglyMeasurable
    (fun x => metric_inner_self_nonneg q x _) (fun x => metric_inner_self_nonneg g x _)
    (fun x hx => ?_) (fun x hx => ?_)
    (integrable_gradient_energy_of_chart_locallyLipschitz g hf hc)).2
  · rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport q hx, map_zero]
  · exact inner_gradFun_le_of_metric_lower_bound g q f x L (hupper x hx)

end RicciFlow.Analysis.Sobolev
