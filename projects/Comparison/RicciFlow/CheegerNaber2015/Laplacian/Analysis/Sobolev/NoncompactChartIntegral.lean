/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.ChartWeakFluxAlgebra

/-! Actual compactly supported integrals in Euclidean chart coordinates. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Compactly supported integrable functions transport to the actual Euclidean
chart density on a possibly noncompact manifold. -/
theorem integral_eq_euclidean_chart_of_compact_support
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℝ}
    (hf : Integrable f (riemannianVolumeMeasure I M g)) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (chartAt H a).source) :
    (∫ x, f x ∂riemannianVolumeMeasure I M g) =
      ∫ y in Chart.chartTargetEuclid (I := I) a,
        densityOnEuclid g a y * Chart.chartPushedRaw I a f y := by
  have hchart := (integrable_riemannianVolumeMeasure_iff_chartLocalMeasure_of_tsupport_subset
    g a hc (by simpa only [extChartAt_source] using hs)).mp hf
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g a hc hs hchart.aestronglyMeasurable]
  have hmeas : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpres : MeasurePreserving (toEuclidean (E := E)) (modelHaar (E := E)) volume :=
    ⟨hmeas.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  unfold Chart.chartTargetEuclid
  rw [hpres.setIntegral_image_emb hmeas]
  apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) a)
  intro y hy
  dsimp only
  rw [Chart.chartPushedRaw_apply_of_mem a f (show toEuclidean y ∈
    Chart.chartTargetEuclid (I := I) a from ⟨y, hy, rfl⟩)]
  simp only [densityOnEuclid, ContinuousLinearEquiv.symm_apply_apply]
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
