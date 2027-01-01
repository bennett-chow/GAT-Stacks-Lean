/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.LocalMetricComparison

/-! # Comparison of actual nonnegative integrals on one compact set -/
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compare actual local integrals with the dimension factor from the original
metric inequality. The scalar field is continuous only on the compact set. -/
theorem setIntegral_le_of_local_metric_comparison
    (g q : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    {C : ℝ} (hC : 0 < C)
    (hmetric : ∀ x ∈ K, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * g.inner x v v)
    {f : M → ℝ} (hf : ContinuousOn f K) (hf0 : ∀ x ∈ K, 0 ≤ f x) :
    (∫ x in K, f x ∂riemannianVolumeMeasure I M q) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) *
        (∫ x in K, f x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hi : Integrable (K.indicator f) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (hf.integrableOn_compact hK)
  have h0 (x : M) : 0 ≤ K.indicator f x := indicator_nonneg hf0 x
  have h := integral_le_of_local_metric_comparison g q hC zero_le_one hmetric
    hi.aestronglyMeasurable h0 h0 (fun _ hx => indicator_of_notMem hx _)
    (fun _ _ => by rw [one_mul]) hi
  simpa only [mul_one, integral_indicator hK.measurableSet] using h.2

end RicciFlow.Analysis.Integration.Measure
