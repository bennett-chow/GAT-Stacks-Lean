/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianProduct
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Canonical Euclidean product volume with arbitrary Borel representations -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Integral.Measure
variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem integrable_euclidean_product_volume_iff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : SmoothRiemannianMetric J N)
    {W : Type*} [NormedAddCommGroup W] (f : V × N → W) :
    Integrable f ((volume : Measure V).prod (riemannianVolumeMeasure J N h)) ↔
      Integrable f (riemannianVolumeMeasure (𝓘(ℝ, V).prod J) (V × N)
        (euclideanMetric.prod h)) := by
  rcases (inferInstance : BorelSpace V) with ⟨hm⟩
  cases hm
  rw [integrable_riemannianVolumeMeasure_product_iff, riemannianVolumeMeasure_euclideanMetric]

theorem integral_euclidean_product_volume
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : SmoothRiemannianMetric J N)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V × N → W) :
    (∫ p, f p ∂((volume : Measure V).prod (riemannianVolumeMeasure J N h))) =
      ∫ p, f p ∂riemannianVolumeMeasure (𝓘(ℝ, V).prod J) (V × N)
        (euclideanMetric.prod h) := by
  rcases (inferInstance : BorelSpace V) with ⟨hm⟩
  cases hm
  rw [integral_riemannianVolumeMeasure_product_measure, riemannianVolumeMeasure_euclideanMetric]


end DifferentialGeometry.Integral.Measure
